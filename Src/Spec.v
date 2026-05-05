
From QuickChick Require Import QuickChick. Import QcNotation.
From Coq Require Import Bool ZArith List. Import ListNotations.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.

From SYSTEMF Require Import Impl.

Definition mtypeCheck (t: option Term) (ty: Typ) : bool :=
    match t with
    | Some t' => typeCheck Empty t' ty
    | None => true
    end.

Definition prop_SinglePreserve (t: Term) : option bool :=
    let mty := getTyp 40 Empty t in
    match mty with
    | None => None
    | Some mty => Some (mtypeCheck (pstep t) mty)
end.

Definition prop_MultiPreserve (t: Term) : option bool :=
    let mty := getTyp 40 Empty t in
    match mty with
    | None => None
    | Some mty => Some (mtypeCheck (multistep 40 pstep t) mty)
end.


Fixpoint sizeF (t : Term) : nat :=
  match t with
  | (Abs _ t) => 1 + sizeF t
  | (App t1 t2) => 1 + (sizeF t1) + (sizeF t2)
  | (TAbs _ t) => 1 + sizeF t
  | (TApp t _) => 1 + sizeF t
  | _ => 1
end.



