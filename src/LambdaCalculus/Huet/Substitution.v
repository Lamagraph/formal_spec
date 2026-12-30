(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


(* Contribution to the Coq Library   V6.3 (July 1999)                    *)

(****************************************************************************)
(*                 The Calculus of Inductive Constructions                  *)
(*                                                                          *)
(*                                Projet Coq                                *)
(*                                                                          *)
(*                     INRIA                        ENS-CNRS                *)
(*              Rocquencourt                        Lyon                    *)
(*                                                                          *)
(*                                Coq V5.10                                 *)
(*                              Nov 25th 1994                               *)
(*                                                                          *)
(****************************************************************************)

(****************************************************************************)
(*                              Substitution.v                              *)
(*                                                                          *)
(*                                Gerard Huet                               *)
(*                                                                          *)
(****************************************************************************)
(* Developed in V5.8  January 1993                                          *)
(* Ported    to V5.10 January 1995                                          *)
(****************************************************************************)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Terms.
Require Import Reduction.
Require Import Redexes.
Require Import Test.

(****************************)
(*  Substitution of redexes *)
(****************************)

(* Similar to lift_rec of Terms *)



Fixpoint lift_rec_r (L : redexes) : nat -> nat -> redexes :=
  fun k n : nat =>
  match L with
  | Var i => Var (relocate i k n)
  | Fun M => Fun (lift_rec_r M (S k) n)
  | Ap b M N => Ap b (lift_rec_r M k n) (lift_rec_r N k n)
  end.


Definition lift_r (n : nat) (N : redexes) := lift_rec_r N 0 n.

Definition insert_Var (N : redexes) (i k : nat) :=
  match compare k i with
  
      (* k<i *) | inl (inl _) => Var (pred i)
   (* k=i *) | inl _ => lift_r k N
   (* k>i *) | _ => Var i
  end.

(* Similar to subst_rec of Terms *)

Fixpoint subst_rec_r (L : redexes) : redexes -> nat -> redexes :=
  fun (N : redexes) (k : nat) =>
  match L with
  | Var i => insert_Var N i k
  | Fun M => Fun (subst_rec_r M N (S k))
  | Ap b M M' => Ap b (subst_rec_r M N k) (subst_rec_r M' N k)
  end.




Definition subst_r (N M : redexes) := subst_rec_r M N 0.


(* Lifting lemmas *)

Lemma lift_le :
 forall n i k : nat, k <= i -> lift_rec_r (Var i) k n = Var (n + i).
Proof.
intros n i k Hle.
simpl. unfold relocate.
destruct (test k i) as [Hlt | Hgt].
- (* k <= i: relocate = n + i *)
  reflexivity.
- (* k > i: contradicts Hle *)
  lia.
Qed.

Lemma lift_gt : forall n i k : nat, k > i -> lift_rec_r (Var i) k n = Var i.
Proof.
intros n i k Hgt.
simpl. unfold relocate.
destruct (test k i) as [Hlt | Hgt'].
- (* k <= i: contradicts Hgt *)
  lia.
- (* k > i: relocate = i *)
  reflexivity.
Qed.

Lemma lift1 :
 forall (U : redexes) (j i k : nat),
 lift_rec_r (lift_rec_r U i j) (j + i) k = lift_rec_r U i (j + k).
Proof.
induction U as [n | M IHM | b M IHM N IHN]; simpl in |- *; intros.
- (* Var *)
  unfold relocate in |- *; elim (test i n); simpl in |- *.
  elim (test (j + i) (j + n)); simpl in |- *; intros.
  f_equal; lia.
  absurd (i > n); auto; lia.
  elim (test (j + i) n); simpl in |- *; intros; [lia | trivial].
- (* Fun *)
  f_equal; rewrite <- (Nat.add_succ_r j i); exact (IHM j (S i) k).
- (* Ap *)
  f_equal; [apply IHM | apply IHN].
Qed.

Lemma lift_lift_rec :
 forall (U : redexes) (k p n i : nat),
 i <= n ->
 lift_rec_r (lift_rec_r U i p) (p + n) k = lift_rec_r (lift_rec_r U n k) i p.
Proof.
induction U; simpl in |- *; intros.
(* Var *)
unfold relocate in |- *.
elim (test n0 n); elim (test i n); simpl in |- *.
elim (test (p + n0) (p + n)); elim (test i (k + n)); simpl in |- *; intros.
f_equal; lia.
absurd (i > n); auto; lia.
lia.
absurd (n0 > n); auto; lia.
lia.
intros; elim (test (p + n0) (p + n)); simpl in |- *; intros; [lia | trivial].
intros; elim (test (p + n0) n); simpl in |- *; intros; [lia | trivial].
(* Fun *)
f_equal; rewrite <- (Nat.add_succ_r p n); apply (IHU k p (S n) (S i)); lia.
(* Ap *)
f_equal; [exact (IHU1 k p n i H) | exact (IHU2 k p n i H)].
Qed.

Lemma lift_lift :
 forall (U : redexes) (k p n : nat),
 lift_rec_r (lift_r p U) (p + n) k = lift_r p (lift_rec_r U n k).
Proof.
unfold lift_r in |- *; intros; apply lift_lift_rec; trivial; lia.
Qed.

Lemma liftrecO : forall (U : redexes) (n : nat), lift_rec_r U n 0 = U.
Proof.
induction U; simpl in |- *; intros.
- (* Var *)
  unfold relocate; destruct (test n0 n); simpl in *; [trivial | trivial].
- (* Fun *)
  f_equal; exact (IHU (S n)).
- (* Ap *)
  f_equal; [exact (IHU1 n) | exact (IHU2 n)].
Qed.

Lemma liftO : forall U : redexes, lift_r 0 U = U.
Proof.
unfold lift_r in |- *; intro U; apply liftrecO.
Qed.

Lemma lift_rec_lift_rec :
 forall (U : redexes) (n p k i : nat),
 k <= i + n ->
 i <= k -> lift_rec_r (lift_rec_r U i n) k p = lift_rec_r U i (p + n).
Proof.
induction U; simpl in |- *; intros.
(* Var *)
unfold relocate in |- *; elim (test i n); intro P.
elim (test k (n0 + n)); intro Q.
f_equal; lia.
absurd (k > n0 + n); trivial; lia.
elim (test k n); simpl in |- *; [lia | trivial].
(* Fun *)
f_equal; apply (IHU n p (S k) (S i)); [lia | lia].
(* Ap *)
f_equal; [exact (IHU1 n p k i H H0) | exact (IHU2 n p k i H H0)].
Qed.

Lemma lift_rec_lift :
 forall (U : redexes) (n p k i : nat),
 k <= n -> lift_rec_r (lift_r n U) k p = lift_r (p + n) U.
Proof.
unfold lift_r in |- *; intros; rewrite lift_rec_lift_rec; trivial; lia.
Qed.


(* The three cases of substitution of U for (Var n) *)

Lemma subst_eq :
 forall (U : redexes) (n : nat), subst_rec_r (Var n) U n = lift_r n U.
Proof.
simpl in |- *; unfold insert_Var in |- *.
intros; elim (compare n n); intro P.
elim P; intro Q; simpl in |- *; trivial; lia.
absurd (n > n); trivial; lia.
Qed.

Lemma subst_gt :
 forall (U : redexes) (n p : nat),
 n > p -> subst_rec_r (Var n) U p = Var (pred n).
Proof.
simpl in |- *; unfold insert_Var in |- *.
intros U n p H.
destruct (compare p n) as [inner | Hgt]; simpl in *.
- (* p < n or p = n *)
  destruct inner as [Hlt | Heq]; simpl in *; [trivial | lia].
- (* p > n: contradicts n > p *)
  lia.
Qed.

Lemma subst_lt :
 forall (U : redexes) (n p : nat), p > n -> subst_rec_r (Var n) U p = Var n.
Proof.
simpl in |- *; unfold insert_Var in |- *.
intros U n p H.
destruct (compare p n) as [inner | Hgt].
- (* p < n or p = n: contradicts p > n *)
  destruct inner as [Hlt | Heq]; [lia | lia].
- (* p > n: goal Var n = Var n *)
  trivial.
Qed.

(* Substitution lemma *)

Lemma lift_rec_subst_rec :
 forall (U V : redexes) (k p n : nat),
 lift_rec_r (subst_rec_r V U p) (p + n) k =
 subst_rec_r (lift_rec_r V (S (p + n)) k) (lift_rec_r U n k) p.
Proof.
induction V.
(* 2 Fun *) 
2: simpl in |- *; intros; f_equal; rewrite <- (Nat.add_succ_l p n); exact (IHV k (S p) n).
(* 3 Ap *)
2: simpl in |- *; intros; f_equal; [exact (IHV1 k p n) | exact (IHV2 k p n)].
(* 1 Var *)
intros; simpl in |- *.
unfold insert_Var, relocate in |- *.
elim (compare p n); intro P.
- (* 1.1  P = inl: {p<n}+{p=n} *)
  destruct P as [Plt | Peq]; [
  (* 1.1.1 Plt: p < n *)
  ( elim (test (S (p + n0)) n); intro Q; [
    (* 1.1.1.1 Q = inl: S(p+n0) <= n *)
    ( elim (compare p (k + n)); intro R; [
      (* 1.1.1.1.1 R = inl: {p<k+n}+{p=k+n} *)
      ( elim R; intro R1; simpl in |- *; [
        (* 1.1.1.1.1.1 R1 = inl: p < k+n *)
        ( unfold relocate in |- *; elim (test (p + n0) (pred n)); intro S; simpl in |- *; f_equal; lia )
      | (* 1.1.1.1.1.2 R1 = inr: p = k+n *)
        lia
      ] )
    | (* 1.1.1.1.2 R = inr: p > k+n *)
      lia
    ] )
  | (* 1.1.1.2 Q = inr: S(p+n0) > n *)
    ( elim (compare p n); intro R; [
      (* 1.1.1.2.1 R = inl: {p<n}+{p=n} *)
      ( elim R; intro R1; simpl in |- *; [
        (* 1.1.1.2.1.1 R1 = inl: p < n *)
        ( unfold relocate in |- *; elim (test (p + n0) (pred n)); intro C; simpl in |- *; [ lia | trivial ] )
      | (* 1.1.1.2.1.2 R1 = inr: p = n *)
        lia
      ] )
    | (* 1.1.1.2.2 R = inr: p > n *)
      lia
    ] )
  ] )
  | (* 1.1.2 Peq: p = n *)
  ( rewrite Peq; elim (test (S (n + n0)) n); intro Q; [
    (* 1.1.2.1 Q = inl: S(n+n0) <= n *)
    lia
  | (* 1.1.2.2 Q = inr: S(n+n0) > n *)
    ( elim (compare n n); intro R; simpl in |- *; [
      (* 1.1.2.2.1 R = inl: {n<n}+{n=n} *)
      ( elim R; intro R1; simpl in |- *; [ lia | exact (lift_lift U k n n0) ] )
    | (* 1.1.2.2.2 R = inr: n > n *)
      lia
    ] )
  ] )
  ].
- (* 1.2  P = inr: p > n *)
  elim (test (S (p + n0)) n); intro Q; [
  (* 1.2.1 Q = inl: S(p+n0) <= n *)
  lia
  | (* 1.2.2 Q = inr: S(p+n0) > n *)
  ( elim (compare p n); intro R; simpl in |- *; [
    (* 1.2.2.1 R = inl: {p<n}+{p=n} *)
    ( elim R; intro R1; simpl in |- *; [ lia | lia ] )
  | (* 1.2.2.2 R = inr: p > n *)
    ( unfold relocate in |- *; elim (test (p + n0) n); intro C; simpl in |- *; [ lia | trivial ] )
  ] )
  ].
Qed.

Lemma lift_subst :
 forall (U V : redexes) (k n : nat),
 lift_rec_r (subst_r U V) n k =
 subst_r (lift_rec_r U n k) (lift_rec_r V (S n) k).
Proof.
unfold subst_r in |- *; intros.
replace (S n) with (S (0 + n)).
elim lift_rec_subst_rec; trivial; lia.
simpl in |- *; trivial; lia.
Qed.

Lemma subst_rec_lift_rec1 :
 forall (U V : redexes) (n p k : nat),
 k <= n ->
 subst_rec_r (lift_rec_r U k p) V (p + n) =
 lift_rec_r (subst_rec_r U V n) k p.
Proof.
induction U; intros; simpl in |- *.
2: f_equal; rewrite <- (Nat.add_succ_r p n); apply (IHU V (S n) p (S k)); lia.
2: f_equal; [exact (IHU1 V n p k H) | exact (IHU2 V n p k H)].
unfold relocate, insert_Var in |- *.
case (test k n) as [P | P];
[
(* Goal 1: P : k <= n *)
case (compare n0 n) as [[Hn0lt | Hn0eq] | Hn0gt];
case (compare (p + n0) (p + n)) as [[Hp0lt | Hp0eq] | Hp0gt];
[
(* 1.1 n0<n, p+n0<p+n *)
simpl; unfold relocate; f_equal; destruct (test k (pred n)); lia
| lia | lia
| lia
| (* 1.5 n0=n, p+n0=p+n *) (rewrite Hn0eq; symmetry; apply (lift_rec_lift V n p k 0); lia)
| lia
| lia | lia
| (* 1.9 n0>n, p+n0>p+n *) (simpl; unfold relocate; f_equal; destruct (test k n); lia)
]
|
(* Goal 2: P : k > n *)
case (compare n0 n) as [[Hn0lt | Hn0eq] | Hn0gt];
case (compare (p + n0) n) as [[Hp0lt | Hp0eq] | Hp0gt];
[
lia | lia | lia
| lia | lia | lia
| lia | lia
| (* 2.9 n0>n, p+n0>n *) (simpl; unfold relocate; f_equal; destruct (test k n); lia)
]
].
Qed.

Lemma subst_rec_lift1 :
 forall (U V : redexes) (n p : nat),
 subst_rec_r (lift_r p U) V (p + n) = lift_r p (subst_rec_r U V n).
Proof.
unfold lift_r in |- *; intros; rewrite subst_rec_lift_rec1;
 trivial; lia.
Qed.


Lemma subst_rec_lift_rec :
 forall (U V : redexes) (p q n : nat),
 q <= p + n ->
 n <= q -> subst_rec_r (lift_rec_r U n (S p)) V q = lift_rec_r U n p.
Proof.
induction U as [n0 | M IHM | b M IHM N IHN]; intros; simpl in |- *.
(* Var *)
unfold insert_Var, relocate in |- *; simpl in |- *.
case (test n n0) as [Ple | Pgt];
[
(* Case A: n <= n0 *)
case (compare q (S (p + n0))) as [[Hlt | Heq] | Hgt];
[ f_equal; trivial | lia | lia ]
|
(* Case B: n > n0 *)
case (compare q n0) as [[Hlt | Heq] | Hgt];
[ lia | lia | trivial ]
].
(* Fun *)
f_equal; apply (IHM V p (S q) (S n)); [lia | lia].
(* Ap *)
f_equal; [exact (IHM V p q n H H0) | exact (IHN V p q n H H0)].
Qed.

Lemma subst_rec_lift :
 forall (U V : redexes) (p q : nat),
 q <= p -> subst_rec_r (lift_r (S p) U) V q = lift_r p U.
Proof.
unfold lift_r in |- *; intros; rewrite subst_rec_lift_rec; trivial; lia.
Qed.

(* subst_rec_subst_rec *)

Lemma subst_rec_subst_rec :
 forall (U V W : redexes) (n p : nat),
 subst_rec_r (subst_rec_r V U p) W (p + n) =
 subst_rec_r (subst_rec_r V W (S (p + n))) (subst_rec_r U W n) p.
Proof.
induction V as [n0 | M IHM | b M IHM N IHN].
(* Fun *)
2: simpl in |- *; intros; f_equal; replace (S (p + n)) with (S p + n);
    [exact (IHM W n (S p)) | lia].
(* Ap *)
2: simpl in |- *; intros; f_equal; [exact (IHM W n p) | exact (IHN W n p)].
(* Var *)
intros W n p.
unfold subst_rec_r at 2 4 in |- *; unfold insert_Var in |- *.
case (compare p n0) as [[Hlt | Heq] | Hgt].
(* Hlt: p < n0 *)
case (compare (S (p + n)) n0) as [[PLt | PEq] | PGt].
(* PLt: S (p+n) < n0 *)
assert (H1 : pred n0 > p + n) by lia.
assert (H2 : pred n0 > p) by lia.
rewrite (subst_gt W (pred n0) (p + n) H1).
rewrite (subst_gt (subst_rec_r U W n) (pred n0) p H2).
trivial.
(* PEq: S (p+n) = n0 *)
assert (Hle : p <= p + n) by lia.
rewrite (subst_rec_lift W (subst_rec_r U W n) (p + n) p Hle).
replace (pred n0) with (p + n);
[ apply subst_eq | rewrite <- PEq; simpl; trivial ].
(* PGt: S (p+n) > n0 *)
assert (H3 : p + n > pred n0) by lia.
rewrite (subst_lt W (pred n0) (p + n) H3).
assert (H4 : n0 > p) by lia.
rewrite (subst_gt (subst_rec_r U W n) n0 p H4).
trivial.
(* Heq: p = n0 *)
rewrite Heq.
case (compare (S (n0 + n)) n0) as [[ELt | EEq] | EGt].
(* ELt: S (n0+n) < n0, impossible *)
lia.
(* EEq: S (n0+n) = n0, impossible *)
lia.
(* EGt: S (n0+n) > n0 *)
rewrite (subst_eq (subst_rec_r U W n) n0).
exact (subst_rec_lift1 U W n n0).
(* Hgt: p > n0 *)
assert (H5 : p + n > n0) by lia.
rewrite (subst_lt W n0 (p + n) H5).
case (compare (S (p + n)) n0) as [[GLt | GEq] | GGt].
(* GLt: S (p+n) < n0, impossible *)
lia.
(* GEq: S (p+n) = n0, impossible *)
lia.
(* GGt: S (p+n) > n0 *)
rewrite (subst_lt (subst_rec_r U W n) n0 p Hgt).
trivial.
Qed.

Lemma subst_rec_subst_0 :
 forall (U V W : redexes) (n : nat),
 subst_rec_r (subst_rec_r V U 0) W n =
 subst_rec_r (subst_rec_r V W (S n)) (subst_rec_r U W n) 0.
Proof.
intros; pattern n at 1 3 in |- *.
replace n with (0 + n).
rewrite (subst_rec_subst_rec U V W n 0); trivial; lia.
simpl in |- *; trivial; lia.
Qed.

(**************************)
(* The Substitution Lemma *)
(**************************)

Lemma substitution :
 forall (U V W : redexes) (n : nat),
 subst_rec_r (subst_r U V) W n =
 subst_r (subst_rec_r U W n) (subst_rec_r V W (S n)).
Proof.
unfold subst_r in |- *; intros; apply subst_rec_subst_0; trivial; lia.
Qed.

(* Substitution preserves compatibility *)

Lemma lift_rec_preserve_comp :
 forall U1 V1 : redexes,
 comp U1 V1 -> forall n m : nat, comp (lift_rec_r U1 m n) (lift_rec_r V1 m n).
Proof.
induction 1; simpl in |- *; auto; lia.
Qed.

Lemma subst_rec_preserve_comp :
 forall U1 V1 U2 V2 : redexes,
 comp U1 V1 ->
 comp U2 V2 ->
 forall n : nat, comp (subst_rec_r U1 U2 n) (subst_rec_r V1 V2 n).
Proof.
induction 1; simpl in |- *.
(* Comp_Var *)
intros H n0. unfold insert_Var in |- *.
case (compare n0 n) as [[Hlt | Heq] | Hgt];
[ auto | unfold lift_r in |- *; apply lift_rec_preserve_comp; trivial; lia | auto ].
(* Comp_Fun *)
intros H2 n. apply Comp_Fun; exact (IHcomp H2 (S n)).
(* Comp_Ap *)
intros H2 n. apply Comp_Ap; [exact (IHcomp1 H2 n) | exact (IHcomp2 H2 n)].
Qed.

Lemma subst_preserve_comp :
 forall U1 V1 U2 V2 : redexes,
 comp U1 V1 -> comp U2 V2 -> comp (subst_r U2 U1) (subst_r V2 V1).
Proof.
intros; unfold subst_r in |- *; apply subst_rec_preserve_comp;
 trivial; lia.
Qed.

(* Substitution preserves regularity *)

Lemma lift_rec_preserve_regular :
 forall U : redexes,
 regular U -> forall n m : nat, regular (lift_rec_r U m n).
Proof.
induction U; simpl in |- *; auto.
induction b.
destruct U1 as [n | V | b' V W]; try (intros H; contradiction).
(* b=true / U1=Fun V *)
intros H n m. simpl in |- *. destruct H as [HV HU2].
split; [exact (IHU1 HV n m) | exact (IHU2 HU2 n m)].
(* b=false *)
intros H n m. destruct H as [HU1 HU2].
split; [exact (IHU1 HU1 n m) | exact (IHU2 HU2 n m)].
Qed.

Lemma subst_rec_preserve_regular :
 forall U V : redexes,
 regular U -> regular V -> forall n : nat, regular (subst_rec_r U V n).
Proof.
intros U V; elim U; simpl in |- *; auto.
(* Var case *)
intros; unfold insert_Var in |- *; case (compare n0 n) as [[Hlt | Heq] | Hgt].
trivial.
unfold lift_r in |- *. apply lift_rec_preserve_regular; trivial.
trivial.
(* Ap case *)
intros b r IHr r0 IHr0 Hb HV n.
induction b.
(* b=true *)
destruct r as [n1 | M | b' M N]; try contradiction.
(* b=true / r=Fun M *)
simpl in |- *. destruct Hb as [HR HR0].
split; [exact (IHr HR HV n) | exact (IHr0 HR0 HV n)].
(* b=false *)
destruct Hb as [HR HR0].
split; [exact (IHr HR HV n) | exact (IHr0 HR0 HV n)].
Qed.

Lemma subst_preserve_regular :
 forall U V : redexes, regular U -> regular V -> regular (subst_r U V).
Proof.
unfold subst_r in |- *; intros; apply subst_rec_preserve_regular;
 trivial; lia.
Qed.