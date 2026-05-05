 
From QuickChick Require Import QuickChick. Import QcNotation.
From Coq Require Import Bool ZArith List. Import ListNotations.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.

From SYSTEMF Require Import Impl Spec.

Derive (Arbitrary) for Typ.
Derive (Arbitrary) for Term.

(* Correct version *)
Fixpoint tshift (x : nat) (typ : Typ) : Typ :=
    match typ with
    | (Top) => Top
    | (TVar y) => if x <=? y then TVar (1 + y) 
                else TVar (y)
    | (Arr ty1 ty2) => Arr (tshift x ty1) (tshift x ty2)
    | (All ty1 ty2) => All (tshift x ty1) (tshift (1 + x) ty2)
end.

(* Generator for types *)

Definition withBase {A B C : Type} 
            (fb : B -> G A) (fc : list C -> G A)
            (b : B) (cs : list C) : G A :=
    match cs with 
    | [] => fb b  
    | _ => fc cs
end.

Definition frequency_ {A : Type} (ga : G A) (ias : list (nat * G A)) : G A :=
    let ias' := filter (fun ia => Nat.ltb (fst ia) 0) ias in
    withBase (fun x => x) (fun cs => freq_ ga cs) ga ias'. 

Fixpoint countTVar (e: Env) : nat :=
    match e with
    | Empty => 0
    | EVar e _ => countTVar e 
    | (EBound e _) => 1 + countTVar e
end.

Definition genExactTVar0' (e : Env) : list (G Typ) :=
    match (countTVar e) with
    | O => []
    | n => [ 
            bindGen (choose (0, n - 1)) (fun n' =>
            returnGen (TVar n'))
        ]
end.

Fixpoint go (e : Env) : list Typ :=
    match e with
    | Empty => []
    | EBound e _ => map (tshift 0) (go e)
    | EVar e ty => ty :: go e
end.

Definition genExactVar0' (e : Env) : list (G (Typ)) :=
    map returnGen (go e).

Definition genExactTyp0 (e : Env) : G Typ :=
  let base := returnGen (All Top (Arr (TVar 0) (TVar 0))) in
  let gs := map (fun g =>
                  bindGen g (fun ty =>
                            returnGen (Arr ty ty))) (genExactTVar0' e) in
                            frequency_ base (map (fun g => (1, g)) gs).

Fixpoint genExactTyp (n : nat) (e : Env) : G (Typ) :=
    match n with
    | O => genExactTyp0 e
    | S n' => freq 
        [ (2, (bindGen (oneOf [returnGen Top; genExactTyp n' e]) 
                (fun ty1 => bindGen (genExactTyp n' (EBound e ty1)) 
                            (fun ty2 => returnGen (All ty1 ty2)))))
        ; (2, bindGen (oneOf_ (returnGen Top) (genExactTyp n' e :: genExactTVar0' e))
                (fun ty1 => bindGen (genExactTyp n' (EVar e ty1))
                                (fun ty2 => returnGen (Arr ty1 ty2))))
        ; (1, genExactTyp0 e)
        ]
  end.

(* Generator for terms *)

Fixpoint typ_eqb (t1 t2 : Typ) : bool :=
  match t1, t2 with
  | Top, Top => true
  | All t1a t1b, All t2a t2b => typ_eqb t1a t2a && typ_eqb t1b t2b
  | Arr t1a t1b, Arr t2a t2b => typ_eqb t1a t2a && typ_eqb t1b t2b
  | TVar n1, TVar n2 => Nat.eqb n1 n2
  | _, _ => false
  end.


Fixpoint replaceTyp (n : nat) (ty : Typ) (ty' : Typ) : G Typ :=
    let g1 := if typ_eqb ty ty' then [(n + 2, returnGen (TVar n))] else [(1, returnGen ty)] in
    let g2 := match ty with
                | Arr ty1 ty2 => bindGen (replaceTyp n ty1 ty') 
                                    (fun ty1' => bindGen (replaceTyp n ty2 ty') 
                                    (fun ty2' => returnGen (Arr ty1' ty2')))
                | All ty1 ty2 => bindGen (replaceTyp n ty1 ty')
                                    (fun ty1' => bindGen (replaceTyp (n + 1) ty2 (tshift 0 ty'))
                                    (fun ty2' => returnGen (All ty1' ty2')))
                | _ => frequency_ (returnGen ty) g1
    end in
    frequency_ (returnGen ty) ((n + 2, g2) :: g1).

Fixpoint fetchP (n : nat) (ty : Typ) : bool := 
    match ty with
    | Top => true
    | TVar n' => Nat.leb n n'
    | Arr ty1 ty2 => fetchP n ty1 && fetchP n ty2
    | All ty1 ty2 => fetchP n ty1 && fetchP (n + 1) ty2
end.

Fixpoint tunshift (n : nat) (ty : Typ) : Typ :=
    match ty with
    | Top => Top
    | TVar n' => TVar (n' - n)
    | Arr ty1 ty2 => Arr (tunshift n ty1) (tunshift n ty2)
    | All ty1 ty2 => All (tunshift n ty1) (tunshift (n + 1) ty2)
end.
 
Fixpoint f (n : nat) (ty : Typ) : list Typ :=
    let l1 := if fetchP n ty then [tunshift n ty] else [] in
    let l2 := match ty with
                | Arr ty1 ty2 => f n ty1 ++ f n ty2
                | All ty1 ty2 => f n ty1 ++ f (n + 1) ty2
                | _ => []
        end in l1 ++ l2.

Definition fetchCandidateTyps (ty : Typ) : list Typ :=  [Top]. 

Definition genCand (ty : Typ) : G (option Typ) :=
    let cands := fetchCandidateTyps ty in
    if cands then oneOf_ (returnGen (Some Top)) (map (fun x => returnGen (Some x)) cands) else returnGen (None).  

Definition genReplace (ty : Typ) : (G (option (Typ * Typ))) :=
    bindGen (genCand ty)
    (fun mty1 => match mty1 with
                | None => returnGen (None)
                | Some ty1 => bindGen (replaceTyp 0 (tshift 0 ty) (tshift 0 ty1))
                                    (fun ty2 => returnGen (Some (ty1, ty2)))
                end
    )
.

Fixpoint tlift (n : nat) (ty : Typ) : Typ := 
    match n with
    | O => ty
    | S n' => tlift n' (tshift 0 ty)
end.

Fixpoint genBoundHelper (n: nat) (m : nat) (e : Env) (ty : Typ) : list (Term) :=
    match e with 
    | Empty => []
    | EBound e _ => genBoundHelper n (1 + m) e ty
    | EVar e ty' => let rest := genBoundHelper (1 + n) m e ty in 
                        if typ_eqb ty (tlift m ty') then (Var n) :: rest else rest
end.

Definition genBoundVars' (e : Env) (ty : Typ) : list (G Term) :=
    map returnGen (genBoundHelper 0 0 e ty).


Definition genBoundVars (e : Env) (ty : Typ) : G (option Term) :=
    oneOf_ (returnGen None) (map (fmap Some) (genBoundVars' e ty))
.

Fixpoint genExactTerm0 (e : Env) (ty : Typ) : G (option Term) :=
    backtrack [(1,
    match ty with
    | Arr ty1 ty2 => bindGen (genExactTerm0 (EVar e ty1) ty2)
                        (fun e' => match e' with
                                    | None => returnGen None
                                    | Some e'' => returnGen (Some (Abs ty1 e''))
                                    end)
    | All ty1 ty2 => bindGen (genExactTerm0 (EBound e ty1) ty2)
                        (fun e' => match e' with
                                    | None => returnGen None
                                    | Some e'' => returnGen (Some (TAbs ty1 e''))
                                    end)
    | _ => returnGen None 
    end); (1, genBoundVars e ty)].

Fixpoint genExactTerm (n : nat) (e : Env) (ty : Typ) : G (option Term) :=
    match n with
    | O => genExactTerm0 e ty
    | S n' => backtrack [
                        (1, genExactTerm0 e ty);
                        (1, match ty with
                            | Arr ty1 ty2 => bindGen (genExactTerm0 (EVar e ty1) ty2)
                                                (fun e' => match e' with
                                                        | None => returnGen None
                                                        | Some e'' => returnGen (Some (Abs ty1 e''))
                                                        end)
                            | All ty1 ty2 => bindGen (genExactTerm0 (EBound e ty1) ty2)
                                                (fun e' => match e' with
                                                            | None => returnGen None
                                                            | Some e'' => returnGen (Some (TAbs ty1 e''))
                                                            end)
                            | _ => returnGen None 
                        end);
                         (1, bindGen (genExactTyp n' e)
                                (fun ty1 => bindGen (genExactTerm n' e (Arr ty1 ty))
                                                (fun t1 => bindGen (genExactTerm n' e ty1)
                                                            (fun t2 => match t1, t2 with
                                                                    | None, _ => returnGen None
                                                                    | _, None => returnGen None
                                                                    | Some t1', Some t2' => returnGen (Some (App t1' t2'))
                                                                    end)           
                                                            )  
                                                )
                        );
                        (1, bindGen (genExactTyp n' e)
                                (fun ty1 => bindGen (genExactTerm n' e (All ty1 (tshift 0 ty)))
                                                (fun t1 => match t1 with
                                                        | None => returnGen None
                                                        | Some t1' => returnGen (Some (TApp t1' ty1))
                                                        end)
                                )
                        );
                        (1, bindGen (genReplace ty)
                                (fun tup => match tup with
                                            | None => returnGen None
                                            | Some (ty2, ty12) => bindGen (genExactTerm n' e (All ty2 ty12))
                                                                    (fun t1 => match t1 with 
                                                                            | None => returnGen None
                                                                            | Some t1' => returnGen (Some (TApp t1' ty2))
                                                                            end                                                                  
                                                                    ) 
                                            end 
                                )
                        )                                                   
    ]
end.

Definition gSized := 
    typ <- genExactTyp 5 Empty ;;
    genExactTerm 5 Empty typ.

Definition test_prop_SinglePreserve :=
  forAllMaybe gSized (fun (t: Term) =>
    prop_SinglePreserve t).

Definition test_prop_MultiPreserve :=
  forAllMaybe gSized (fun (t: Term) =>
    prop_MultiPreserve t).

QuickChick test_prop_SinglePreserve.
QuickChick test_prop_MultiPreserve.