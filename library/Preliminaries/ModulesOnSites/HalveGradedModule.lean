/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Preliminaries.ModulesOnSites.DoubleDegrees
public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType

/-!
# The even and the odd half of a graded module over an algebra with doubled degrees

Let $\mathcal{A}$ be a graded algebra of sheaves of modules and $\mathcal{M}$ a graded module over
the algebra with $\mathcal{A}_m$ in degree $2m$.  For an integer $e$ the sheaves $\mathcal{M}_{2m +
e}$, $m \in \mathbb{Z}$, form a graded $\mathcal{A}$-module, of finite type if $\mathcal{M}$ is.

## Main definitions

* `SheafOfModules.GradedModule.smulOfAddEq`: the action $\mathcal{M}_n \times \mathcal{B}_i \to
  \mathcal{M}_l$ for $n + i = l$.
* `SheafOfModules.GradedModule.halve`: the graded $\mathcal{A}$-module $\bigoplus_m
  \mathcal{M}_{2m + e}$.
* `SheafOfModules.GradedModule.halvePieceIso`: its piece of degree $m$ is $\mathcal{M}_{2m + e}$.

## Main results

* `SheafOfModules.GradedModule.halve_smulOfAddEq`: the action on it.
* `SheafOfModules.GradedModule.isFiniteType_halve`: it is of finite type if $\mathcal{M}$ is.

## Tags

graded module, sheaf of modules, finite type
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe t a m v₁ u₁

noncomputable section

namespace SheafOfModules.GradedModule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

section Action

variable {B : GradedAlgebra.{t, a} R} (M : GradedModule.{t, a, m} B)

/-- The action $\mathcal{M}_n \times \mathcal{B}_i \to \mathcal{M}_l$ of a graded algebra on a
graded module for $n + i = l$. -/
def smulOfAddEq (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ) :
    (M.piece n).val.obj U →+ (B.piece i).val.obj U →+ (M.piece l).val.obj U :=
  h ▸ M.smul n i U

/-- Transporting the action to the degree `l = n + i` does not change the product:
`smulOfAddEq n i l h U x y` and the product `x · y` of the graded module are equal, as elements of
the sections of $\mathcal{M}_l$ and of $\mathcal{M}_{n + i}$. -/
theorem smulOfAddEq_heq (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ) (x : (M.piece n).val.obj U)
    (y : (B.piece i).val.obj U) : HEq (M.smulOfAddEq n i l h U x y) (M.smul n i U x y) := by
  subst h
  rfl

/-- The action $\mathcal{M}_n \times \mathcal{B}_i \to \mathcal{M}_l$, $n + i = l$, is linear in the
first variable: $(r x) \cdot y = r (x \cdot y)$ for a section $r$ of the sheaf of rings. -/
theorem smulOfAddEq_smul_left (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ) (r : R.obj.obj U)
    (x : (M.piece n).val.obj U) (y : (B.piece i).val.obj U) :
    M.smulOfAddEq n i l h U (r • x) y = r • M.smulOfAddEq n i l h U x y := by
  subst h
  exact M.smul_smul_left n i U r x y

/-- The action $\mathcal{M}_n \times \mathcal{B}_i \to \mathcal{M}_l$, $n + i = l$, is linear in the
second variable: $x \cdot (r y) = r (x \cdot y)$ for a section $r$ of the sheaf of rings. -/
theorem smulOfAddEq_smul_right (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ) (r : R.obj.obj U)
    (x : (M.piece n).val.obj U) (y : (B.piece i).val.obj U) :
    M.smulOfAddEq n i l h U x (r • y) = r • M.smulOfAddEq n i l h U x y := by
  subst h
  exact M.smul_smul_right n i U r x y

/-- The action $\mathcal{M}_n \times \mathcal{B}_i \to \mathcal{M}_l$, $n + i = l$, commutes with
the restriction maps. -/
theorem map_smulOfAddEq (n i l : ℤ) (h : n + i = l) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (M.piece n).val.obj U) (y : (B.piece i).val.obj U) :
    (M.piece l).val.map f (M.smulOfAddEq n i l h U x y) =
      M.smulOfAddEq n i l h V ((M.piece n).val.map f x) ((B.piece i).val.map f y) := by
  subst h
  exact M.smul_naturality n i f x y

/-- The action is associative: $(x \cdot y) \cdot z = x \cdot (y z)$ for sections $x$ of
$\mathcal{M}_n$, $y$ of $\mathcal{B}_i$ and $z$ of $\mathcal{B}_j$, where the degrees of the
products are given by equalities of integers. -/
theorem smulOfAddEq_assoc (n i j p q l : ℤ) (h₁ : n + i = p) (h₂ : p + j = l) (h₃ : i + j = q)
    (h₄ : n + q = l) (U : Cᵒᵖ) (x : (M.piece n).val.obj U) (y : (B.piece i).val.obj U)
    (z : (B.piece j).val.obj U) :
    M.smulOfAddEq p j l h₂ U (M.smulOfAddEq n i p h₁ U x y) z =
      M.smulOfAddEq n q l h₄ U x ((B.mulOfEq i j q h₃).app U y z) := by
  subst h₁ h₃
  exact eq_of_heq ((M.smulOfAddEq_heq _ _ _ h₂ U _ _).trans
    ((M.smul_mul n i j U x y z).trans (M.smulOfAddEq_heq _ _ _ h₄ U _ _).symm))

/-- The unit of the graded algebra acts as the identity: $x \cdot 1 = x$ for a section $x$ of
$\mathcal{M}_n$. -/
theorem smulOfAddEq_one (n : ℤ) (U : Cᵒᵖ) (x : (M.piece n).val.obj U) :
    M.smulOfAddEq n 0 n (add_zero n) U x (B.one.eval U) = x :=
  eq_of_heq ((M.smulOfAddEq_heq _ _ _ _ U _ _).trans (M.smul_one n U x))

/-- The product of a section $x$ of $\mathcal{M}_d$ with a section $y$ of $\mathcal{B}_{k - d}$, as
a section of $\mathcal{M}_k$, is the action `smulOfAddEq` for the equality $d + (k - d) = k$. -/
theorem smulSection_eq_smulOfAddEq (k d : ℤ) {U : Cᵒᵖ} (x : (M.piece d).val.obj U)
    (y : (B.piece (k - d)).val.obj U) :
    M.smulSection k x y = M.smulOfAddEq d (k - d) k (by lia) U x y :=
  eq_of_heq ((heq_castHom M.piece _ U _).trans (M.smulOfAddEq_heq _ _ _ _ U _ _).symm)

/-- The action does not change when the second factor $y$, a section of $\mathcal{B}_i$, is regarded
as a section of $\mathcal{B}_{i'}$ for an equality $i = i'$. -/
theorem smulOfAddEq_castHom (n i i' l : ℤ) (h : n + i = l) (hi : i = i') (U : Cᵒᵖ)
    (x : (M.piece n).val.obj U) (y : (B.piece i).val.obj U) :
    M.smulOfAddEq n i' l (hi ▸ h) U x (castHom B.piece hi U y) = M.smulOfAddEq n i l h U x y := by
  subst hi
  rfl

end Action

variable {A : GradedAlgebra.{t, a} R} [HasZeroObject (SheafOfModules.{a} R)]

variable (M : GradedModule.{t, a, m} A.doubleDegrees) (e : ℤ)

/-- The action of $\mathcal{A}_i$ on $\mathcal{M}_{2n + e}$, where $\mathcal{A}_i$ is the piece of
degree $2i$ of the algebra with doubled degrees. -/
def halveSMul (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ) :
    (M.piece (2 * n + e)).val.obj U →+ (A.piece i).val.obj U →+
      (M.piece (2 * l + e)).val.obj U :=
  (M.smulOfAddEq (2 * n + e) (2 * i) (2 * l + e) (by lia) U).compl₂
    ((A.doubleDegreesPieceIso i (2 * i) rfl).inv.val.app U).hom.toAddMonoidHom

/-- The action of a section $y$ of $\mathcal{A}_i$ on a section $x$ of $\mathcal{M}_{2n + e}$ is the
product of $x$ with $y$, regarded as a section of degree $2i$ of the algebra with doubled
degrees. -/
theorem halveSMul_apply (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ)
    (x : (M.piece (2 * n + e)).val.obj U) (y : (A.piece i).val.obj U) :
    M.halveSMul e n i l h U x y =
      M.smulOfAddEq (2 * n + e) (2 * i) (2 * l + e) (by lia) U x
        ((A.doubleDegreesPieceIso i (2 * i) rfl).inv.val.app U y) := rfl

private theorem halveSMul_halveSMul_heq {n i j l : ℤ} (h : n + (i + j) = l) (h' : n + i + j = l)
    {U : Cᵒᵖ} (x : (M.piece (2 * n + e)).val.obj U) (y : (A.piece i).val.obj U)
    (z : (A.piece j).val.obj U) :
    HEq (M.halveSMul e (n + i) j (n + i + j) rfl U (M.halveSMul e n i (n + i) rfl U x y) z)
      (M.halveSMul e n (i + j) l h U x ((A.mul i j).app U y z)) := by
  subst h'
  refine heq_of_eq ?_
  rw [halveSMul_apply, halveSMul_apply, halveSMul_apply,
    M.smulOfAddEq_assoc _ _ _ _ (2 * (i + j)) _ _ _ (by lia) (by lia),
    A.doubleDegrees_mulOfEq_inv _ _ _ i j (i + j) _ rfl rfl rfl rfl]
  rfl

private theorem halveSMul_one_heq {n l : ℤ} (h : n + 0 = l) {U : Cᵒᵖ}
    (x : (M.piece (2 * n + e)).val.obj U) :
    HEq (M.halveSMul e n 0 l h U x (A.one.eval U)) x := by
  obtain rfl : n = l := (add_zero n).symm.trans h
  refine heq_of_eq ?_
  rw [halveSMul_apply]
  exact M.smulOfAddEq_one _ U x

/-- For a graded module $\mathcal{M}$ over the graded algebra $\mathcal{A}$ with doubled degrees and
an integer $e$, the graded $\mathcal{A}$-module with $\mathcal{M}_{2m + e}$ in degree $m$. -/
def halve : GradedModule.{t, a, m} A where
  piece n := M.piece (2 * n + e)
  smul n i U := M.halveSMul e n i (n + i) rfl U
  smul_smul_left n i U r x y := M.smulOfAddEq_smul_left _ _ _ _ U r x _
  smul_smul_right n i U r x y :=
    (congrArg (M.smulOfAddEq (2 * n + e) (2 * i) (2 * (n + i) + e) (by lia) U x)
      (map_smul ((A.doubleDegreesPieceIso i (2 * i) rfl).inv.val.app U).hom r y)).trans
        (M.smulOfAddEq_smul_right _ _ _ _ U r x _)
  smul_naturality n i U V f x y := by
    refine (M.map_smulOfAddEq _ _ _ _ f x _).trans (congrArg _ ?_)
    exact (PresheafOfModules.naturality_apply (A.doubleDegreesPieceIso i (2 * i) rfl).inv.val
      f y).symm
  smul_mul n i j U x y z := by
    exact M.halveSMul_halveSMul_heq e rfl (add_assoc n i j) x y z
  smul_one n U x := by
    exact M.halveSMul_one_heq e rfl x

/-- The piece of degree $n$ of `SheafOfModules.GradedModule.halve` is equal to
$\mathcal{M}_{2n + e}$. -/
@[simp]
theorem halve_piece (n : ℤ) : (M.halve e).piece n = M.piece (2 * n + e) := rfl

/-- The piece of degree $m$ of `SheafOfModules.GradedModule.halve` is $\mathcal{M}_{2m + e}$. -/
def halvePieceIso (n : ℤ) : (M.halve e).piece n ≅ M.piece (2 * n + e) := Iso.refl _

/-- The action of $\mathcal{A}$ on `SheafOfModules.GradedModule.halve` is that of the algebra with
doubled degrees on $\mathcal{M}$. -/
theorem halve_smulOfAddEq (n i l : ℤ) (h : n + i = l) (U : Cᵒᵖ)
    (x : ((M.halve e).piece n).val.obj U) (y : (A.piece i).val.obj U) :
    (M.halvePieceIso e l).hom.val.app U ((M.halve e).smulOfAddEq n i l h U x y) =
      M.smulOfAddEq (2 * n + e) (2 * i) (2 * l + e) (by lia) U
        ((M.halvePieceIso e n).hom.val.app U x)
        ((A.doubleDegreesPieceIso i (2 * i) rfl).inv.val.app U y) := by
  subst h
  rfl

/-- The product of a section and a coefficient for `halve`, for a section of $\mathcal{M}$ of the
parity of $e$. -/
private lemma halve_smulSection (k d d' : ℤ) (hd : 2 * d' + e = d) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (M.piece d).val.obj U) (c : (A.doubleDegrees.piece (2 * k + e - d)).val.obj V) :
    (M.halve e).smulSection k (((M.halve e).piece d').val.restrictₛₗ f
        (castHom M.piece hd.symm U x))
      ((A.doubleDegreesPieceIso (k - d') (2 * (k - d')) rfl).hom.val.app V
        (castHom A.doubleDegrees.piece (show 2 * k + e - d = 2 * (k - d') by lia) V c)) =
      M.smulSection (2 * k + e) ((M.piece d).val.restrictₛₗ f x) c := by
  rw [smulSection_eq_smulOfAddEq, smulSection_eq_smulOfAddEq]
  refine (M.halve_smulOfAddEq e d' (k - d') k (by lia) V _ _).trans ?_
  subst hd
  refine (congrArg _ (A.doubledPieceIso_hom_inv_apply _ _ _ V _)).trans ?_
  exact M.smulOfAddEq_castHom (2 * d' + e) _ (2 * (k - d')) (2 * k + e) (by lia) (by lia) V _ c

/-- A section of $\mathcal{M}$ of degree $d$ as a section of `halve`, or zero if $d - e$ is odd. -/
private def halveSection (d : ℤ) {U : Cᵒᵖ} (x : (M.piece d).val.obj U) :
    ((M.halve e).piece ((d - e) / 2)).val.obj U :=
  if h : 2 * ((d - e) / 2) + e = d then castHom M.piece h.symm U x else 0

/-- The coefficient over $\mathcal{A}$ corresponding to one over the algebra with doubled degrees,
or zero if $d - e$ is odd. -/
private def halveCoefficient (k d : ℤ) {U : Cᵒᵖ}
    (c : (A.doubleDegrees.piece (2 * k + e - d)).val.obj U) :
    (A.piece (k - (d - e) / 2)).val.obj U :=
  if h : 2 * ((d - e) / 2) + e = d then
    (A.doubleDegreesPieceIso (k - (d - e) / 2) _ rfl).hom.val.app U
      (castHom A.doubleDegrees.piece (show 2 * k + e - d = 2 * (k - (d - e) / 2) by lia) U c)
  else 0

/-- The products of the sections and coefficients above are those for $\mathcal{M}$: in the wrong
parity the coefficients vanish. -/
private lemma halveSection_smul (k d : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (x : (M.piece d).val.obj U)
    (c : (A.doubleDegrees.piece (2 * k + e - d)).val.obj V) :
    (M.halve e).smulSection k (((M.halve e).piece _).val.restrictₛₗ f (M.halveSection e d x))
        (halveCoefficient e k d c) =
      M.smulSection (2 * k + e) ((M.piece d).val.restrictₛₗ f x) c := by
  by_cases h : 2 * ((d - e) / 2) + e = d
  · have h₁ : M.halveSection e d x = castHom M.piece h.symm U x := dite_eq_left h
    rw [h₁, halveCoefficient, dite_eq_left h]
    exact M.halve_smulSection e k d _ h f x c
  · have := A.subsingleton_doubledPiece (2 * k + e - d) (by rintro ⟨r, hr⟩; lia) V
    have hc : c = 0 := Subsingleton.elim (α := (A.doubledPiece _).val.obj V) _ _
    rw [halveCoefficient, dite_eq_right h, hc, map_zero]
    exact (map_zero _).symm

/-- If the graded module $\mathcal{M}$ is of finite type over the algebra with doubled degrees, then
$\bigoplus_m \mathcal{M}_{2m + e}$ is of finite type over $\mathcal{A}$: it is generated by the
generators of the same parity as $e$. -/
theorem isFiniteType_halve [hM : M.IsFiniteType] : (M.halve e).IsFiniteType where
  exists_generators := by
    obtain ⟨ι, U, hU, h⟩ := hM.exists_generators
    refine ⟨ι, U, hU, fun i ↦ ?_⟩
    obtain ⟨n, d, s, hs⟩ := h i
    refine ⟨n, fun j ↦ (d j - e) / 2, fun j ↦ M.halveSection e (d j) (s j), fun k V f x ↦ ?_⟩
    refine J.superset_covering ?_ (hs (2 * k + e) V f x)
    rintro W g ⟨c, hc⟩
    exact ⟨fun j ↦ halveCoefficient e k (d j) (c j),
      (Finset.sum_congr rfl fun j _ ↦ M.halveSection_smul e k (d j) _ (s j) (c j)).trans hc⟩

end SheafOfModules.GradedModule
