From QuickChick Require Import QuickChick. Import QcNotation.
From Coq Require Import Bool ZArith List. Import ListNotations.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.

Inductive Typ := 
| Top : Typ
| TVar : nat -> Typ
| Arr : Typ -> Typ -> Typ
| All : Typ -> Typ -> Typ
.

#[export] Instance dec_type (t1 t2 : Typ) : Dec (t1 = t2).
Proof. dec_eq. Defined.

Derive (Show) for Typ.

Inductive Term :=
| Var : nat -> Term
| Abs : Typ -> Term -> Term
| App : Term -> Term -> Term
| TAbs : Typ -> Term -> Term
| TApp : Term -> Typ -> Term
.

Derive (Show) for Term.

(* -- shifting and substitution -- *)

Fixpoint tshift (x : nat) (typ : Typ) : Typ :=
    match typ with
    | (Top) => Top
    | (TVar y) => (*! *)
                if x <=? y then TVar (1 + y) 
                else TVar (y)
                (*!! tshift_tvar_all *)
                (*! 
                    TVar (1 + y)
                *)
                (*!! tshift_tvar_no_incr *)
                (*! 
                    TVar y
                *)
    | (Arr ty1 ty2) => Arr (tshift x ty1) (tshift x ty2)
    | (All ty1 ty2) => (*! *)
                    All (tshift x ty1) (tshift (1 + x) ty2)
                    (*!! tshift_all_no_incr *)
                    (*! 
                        All (tshift x ty1) (tshift x ty2)
                    *)
end.

Fixpoint shift (x : Z) (t : Term) : Term :=
    match t with
    | (Var y) => (*! *)
                if (Z.to_nat x) <=? y then Var (1 + y) else Var y
                (*!! shift_var_all *)
                (*! 
                    Var (1 + y)            
                *)
                (*!! shift_var_no_incr *)
                (*! 
                    Var y     
                *)
    | (Abs ty1 t2) => (*! *)
                    Abs ty1 (shift (Z.of_nat (1 + (Z.to_nat x))) t2)
                    (*!! shift_abs_no_incr *)
                    (*!
                        Abs ty1 (shift x t2)
                    *)
    | (App t1 t2) => App (shift x t1) (shift x t2)
    | (TAbs ty1 t2) => TAbs ty1 (shift x t2)
    | (TApp t1 ty2) => TApp (shift x t1) ty2
end.

Fixpoint shiftTyp (x : nat) (t : Term) : Term :=
    match t with
    | (Var y) => Var y
    | (Abs ty1 t2) => Abs (tshift x ty1) (shiftTyp x t2)
    | (App t1 t2) => App (shiftTyp x t1) (shiftTyp x t2)
    | (TAbs ty1 t2) => (*! *)
                    TAbs (tshift x ty1) (shiftTyp (1 + x) t2)
                    (*!! shift_typ_tabs_no_incr *)
                    (*
                        TAbs (tshift x ty1) (shiftTyp x t2)
                    *)
    | (TApp t1 ty2) => TApp (shiftTyp x t1) (tshift x ty2)
end.

Fixpoint tsubst (ty : Typ) (x : nat) (ty' : Typ) : Typ :=
    match ty with
    | Top  => Top
    | (TVar y)  => (*! *)
        if y <? x then 
            TVar y
        else
            if y =? x then ty' else TVar (y - 1)
        (*!! tsubst_tvar_flip *)
        (* 
            if y <? x then 
                TVar (y - 1)
            else
                if y =? x then ty' else TVar y
        *)
        (*!! tsubst_tvar_no_shift *)
        (*
            if y <? x then 
                TVar y
            else
                if y =? x then ty' else TVar y
        *)
        (*!! tsubst_tvar_over_shift *)
        (*
            if y <? x then 
                TVar (y - 1)
            else
                if y =? x then ty' else TVar (y - 1)
        *)
    | (Arr ty1 ty2) => Arr (tsubst ty1 x ty') (tsubst ty2 x ty')
    | (All ty1 ty2) => (*! *)
                    All (tsubst ty1 x ty') (tsubst ty2 (1 + x) (tshift 0 ty'))
                    (*!! tsubst_all_no_tshift *)
                    (*
                        All (tsubst ty1 x ty') (tsubst ty2 (1 + x) ty')
                    *)
end.

Fixpoint subst (t : Term) (x : nat) (t' : Term) : Term :=
    match t with
    | (Var y) => (*! *)
                if y <? x then
                    Var y
                else    
                    if y =? x then t' else Var (y - 1)
                (*!! subst_var_flip *)
                (*!
                    if y <? x then
                        Var (y - 1)
                    else    
                        if y =? x then t' else Var y
                *)
                (*!! subst_var_no_decr *)
                (*!
                    if y <? x then
                        Var y
                    else    
                        if y =? x then t' else Var y
                *)
    | (Abs ty1 t2) => (*! *)
                    Abs ty1 (subst t2 (1 + x) (shift 0 t'))
                    (*!! subst_abs_no_shift *)
                    (*! 
                        Abs ty1 (subst t2 (1 + x) t')
                    *)
                    (*!! subst_abs_no_incr *)
                    (*! 
                        Abs ty1 (subst t2 x (shift 0 t'))
                    *)
    | (App t1 t2) => App (subst t1 x t') (subst t2 x t')
    | (TAbs ty1 t2) => (*! *)
                    TAbs ty1 (subst t2 x (shiftTyp 0 t'))
                    (*!! subst_tabs_no_shift *)
                    (*!
                        TAbs ty1 (subst t2 x t')
                    *)
    | (TApp t1 ty2) => TApp (subst t1 x t') ty2
end.

Fixpoint substTyp (t : Term) (x : nat) (ty : Typ) : Term :=
    match t with
    | (Var y) => Var y
    | (Abs ty1 t2) => Abs (tsubst ty1 x ty) (substTyp t2 x ty)
    | (App t1 t2) => App (substTyp t1 x ty) (substTyp t2 x ty)
    | (TAbs ty1 t2) => (*! *)
                    TAbs (tsubst ty1 x ty) (substTyp t2 (1 + x) (tshift 0 ty))
                    (*!! subst_typ_tabs_no_incr *)
                    (*! 
                        TAbs (tsubst ty1 x ty) (substTyp t2 x (tshift 0 ty))
                    *)
                    (*!! subst_typ_tabs_no_shift *)
                    (*!
                        TAbs (tsubst ty1 x ty) (substTyp t2 (1 + x) ty)
                    *)
    | (TApp t1 ty2) => TApp (substTyp t1 x ty) (tsubst ty2 x ty)
end.

(* -- stepping -- *)

Definition fromMaybe {A} (a: A) (a' : option A) : A :=
    match a' with
    | Some value => value
    | None => a
    end.

Fixpoint pstep (t : Term) : option Term :=
    match t with
    | (Abs ty t) => 
        t' <- (pstep t) ;;
        Some (Abs ty t')
    | (App (Abs _ t1) t2) =>
        let t1' := fromMaybe t1 (pstep t1) in
        let t2' := fromMaybe t2 (pstep t2) in
            Some (subst t1' 0 t2')
    | (App t1 t2) => 
        match pstep t1, pstep t2 with
        | None, None => None
        | mt1, mt2 => 
            let t1' := fromMaybe t1 (pstep t1) in
            let t2' := fromMaybe t2 (pstep t2) in 
                Some (App t1' t2')
        end
    | (TAbs ty t) => 
        t' <- (pstep t) ;;
        Some (TAbs ty t')
    | (TApp (TAbs _ t) ty) => 
        let t' := fromMaybe t (pstep t) in 
        Some (substTyp t' 0 ty)
    | (TApp t ty) => 
        t' <- (pstep t) ;;
        Some (TApp t' ty)
    | _ => None
end.

(* -- Util -- *)

    (* -- contexts -- *)

Inductive Env :=
| Empty : Env 
| EVar : Env -> Typ -> Env (* type of a variable *)
| EBound : Env -> Typ -> Env (* type of a tvar *)
.

Fixpoint getVar (e : Env) (x : nat) : option Typ :=
    match e, x with
    | (Empty), _ => None
    | (EBound e' _), _ => match (getVar e' x) with
                         | Some ty => Some (tshift 0 ty)
                         | None => None 
                        end
    | (EVar e' ty), 0 => Some ty
    | (EVar e' ty), x' => getVar e' (x' - 1)
end.

Fixpoint getBound (e : Env) (x : nat) : option Typ :=
    match e, x with
    | (Empty), _ => None 
    | (EVar e' ty), x' => getBound e' x
    (* The bound of an EBound lives in e', so it is shifted past the EBound, as getVar does
       for term variables (and as the Haskell FSUB and Racket workloads do).
       get_bound_no_shift returns it unshifted. *)
    | (EBound e' ty), x' => (*! *)
                            match (if x' =? 0 then Some ty else getBound e' (x' - 1)) with
                            | Some ty' => Some (tshift 0 ty')
                            | None => None
                            end
                            (*!! get_bound_no_shift *)
                            (*!
                            if x' =? 0 then 
                                Some ty 
                            else 
                                getBound e' (x' - 1)
                            *)
end. 

(* -- well-formedness -- *)

Fixpoint wfTyp (e : Env) (ty : Typ) : bool :=
    match ty with
    | (Top) => true
    | (TVar x) => match getBound e x with
                  | Some ty' => true
                  | _ => false
                 end
    | (Arr ty1 ty2) => andb (wfTyp e ty1) (wfTyp e ty2)
    | (All ty1 ty2) => andb (wfTyp e ty1) (wfTyp (EBound e ty1) ty2)
end.

Fixpoint wfTerm (e : Env) (t : Term) : bool :=
    match t with
    | (Var x) => match (getVar e x) with
                 | Some ty' => true
                 | _ => false
                end
    | (Abs ty1 t2) => andb (wfTyp e ty1) (wfTerm (EVar e ty1) t2)
    | (App t1 t2) => andb (wfTerm e t1) (wfTerm e t2)
    | (TAbs ty1 t2) => andb (wfTyp e ty1) (wfTerm (EBound e ty1) t2)
    | (TApp t1 ty2) => andb (wfTerm e t1) (wfTyp e ty2)
end. 

Fixpoint wfEnv (e : Env) : bool :=
    match e with
    | (Empty) => true
    | (EVar e ty) => andb (wfTyp e ty) (wfEnv e)
    | (EBound e ty) => andb (wfTyp e ty) (wfEnv e)
end.

    (* -- reduction -- *)

Inductive Ctx :=
| Hole : Ctx 
| AppFun : Ctx -> Term -> Ctx
| AppArg : Ctx -> Term -> Ctx
| TypFun : Ctx -> Typ -> Ctx
.

Fixpoint ctxApp (c : Ctx) (t : Term) : Term :=
    match c with
    | (Hole) => t
    | (AppFun c' t') => App (ctxApp c' t) t' 
    | (AppArg c' t') => App t' (ctxApp c' t)
    | (TypFun c' ty) => TApp (ctxApp c' t) ty
end.

Fixpoint multistep (fuel : nat) (step : (Term -> option Term)) (e : Term) : option Term :=
    match fuel with
    | O => None
    | S fuel' => match step e with
                | None => Some e
                | Some e' => multistep fuel' step e'
                end
end.

Fixpoint isNF (t : Term) : bool :=
    match t with
    | (Var _) => true
    | (Abs _ t') => isNF t'
    | (App (Abs _ _) _) => false
    | (App t1 t2) => andb (isNF t1) (isNF t2)
    | (TAbs _ t') => isNF t'
    | (TApp (TAbs _ _) _) => false
    | (TApp t' _) => isNF t'
end.

(* -- Type -- *)

Fixpoint promoteTVar (fuel : nat) (e : Env) (ty : Typ) : option Typ :=
    match fuel, ty with
    | O, _ => None
    | S fuel', (TVar n) => match (getBound e n) with
                         | Some ty' => promoteTVar fuel' e ty'
                         | _ => None
                        end
    | _, _ => if (negb (andb (wfEnv e) (wfTyp e ty))) then
                None 
              else
                Some ty
end. 

Fixpoint subCheck (fuel : nat) (e : Env) (ty1 : Typ) (ty2 : Typ) : bool :=
    match fuel, ty1, ty2 with
    | O, _, _ => false
    | S fuel', ty1, Top => andb (wfEnv e) (wfTyp e ty1)
    | S fuel', (TVar x1), ty2 => if (ty1 = ty2)? then
                                    andb (wfEnv e) (wfTyp e ty1)
                                else
                                    match (getBound e  x1) with
                                    | Some ty1' => subCheck fuel' e ty1' ty2
                                    | None => false
                                    end
    | S fuel', (Arr s1 s2), (Arr t1 t2) => andb (subCheck fuel' e t1 s1) ((subCheck fuel' e s2 t2))
    | S fuel', (All s1 s2), (All t1 t2) => andb (subCheck fuel' e t1 s1) ((subCheck fuel' (EBound e t1) s2 t2))
    | _, _, _ => false
end.

Fixpoint getTyp (fuel : nat) (e : Env) (t : Term) : option Typ :=
    match t with
    | (Var x) => if (wfEnv e) then (getVar e x) else None
    | (Abs ty1 t2) => match (getTyp fuel (EVar e ty1) t2) with
                      | Some ty2 => Some (Arr ty1 ty2)
                      | None => None
                    end
    | (App t1 t2) => match (getTyp fuel e t1) with
                     | None => None
                     | Some ty1 => match (promoteTVar fuel e ty1) with
                                   | Some (Arr ty11 ty12) => match (getTyp fuel e t2) with
                                                             | Some ty2 => if (subCheck fuel e ty2 ty11) then
                                                                                Some ty12
                                                                           else
                                                                                None
                                                             | _ => None
                                                            end
                                   | _ => None
                                end
                    end
    | (TAbs ty1 t2) => match (getTyp fuel (EBound e ty1) t2) with
                        | Some ty2 => Some (All ty1 ty2)
                        | _ => None 
                      end
    | (TApp t1 ty2) => match (getTyp fuel e t1) with
                        | Some ty1 => match (promoteTVar fuel e ty1) with
                                        | Some (All ty11 ty12) => if (subCheck fuel e ty2 ty11) then
                                                                    Some (tsubst ty12 0 ty2)
                                                                else
                                                                    None 
                                      | _ => None
                                      end
                        | _ => None
                        end
end.                                  

Definition typeCheck (e : Env) (t : Term) (ty : Typ) : bool :=
    match (getTyp 1000 e t) with
    | Some ty' => subCheck 1000 e ty' ty
    | None => false
end.