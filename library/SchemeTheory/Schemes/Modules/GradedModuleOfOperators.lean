/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.SymmetricAlgebraHomogeneousSpan
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.SymmetricAlgebraOperators
public import SchemeTheory.Schemes.Modules.GeneratesAffine
public import SchemeTheory.Schemes.Modules.GradedModuleOfAffineOpens
public import SchemeTheory.Schemes.Modules.GradedModuleOfOperators.Defs
public import SchemeTheory.Schemes.Modules.SymmetricAlgebraSections

/-!
# Graded modules over the symmetric algebra of a module on a scheme

Let $V$ be a quasi-coherent module on a scheme $X$ and $M_n$, $n \in \mathbb{Z}$, modules on $X$.
Commuting operators $\Gamma(U, M_n) \to \Gamma(U, M_{n+2})$ for the sections of $V$ over the affine
open subsets $U$, compatible with restriction to principal open subsets, define a graded module over
$\operatorname{Sym}(V)$, with $V$ in degree two, with pieces $M_n$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.gradedModuleOfSectionOperators`: the graded module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.gradedModuleOfSectionOperators_smul_gen`: the action of the
  sections of $V$.
* `AlgebraicGeometry.Scheme.Modules.exists_generates_gradedModuleOfSectionOperators`: finitely many
  homogeneous generators over an affine open subset, for quasi-coherent $M_n$ with finite modules of
  sections, from finiteness of their sum over a polynomial ring.

## Implementation notes

The graded modules are AxiomMath's `SheafOfModules.GradedModule`, which are right modules; as
$\operatorname{Sym}(V)$ is commutative and $V$ is in even degree, no sign is involved.

## Tags

symmetric algebra, graded module, gluing
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace DirectSum

universe u

noncomputable section

namespace AlgebraicGeometry

section Operators

variable {X : Scheme.{u}} (E : SheafOfModules.{u} X.ringCatSheaf) [E.IsQuasicoherent]
  {M : ℤ → SheafOfModules.{u} X.ringCatSheaf}
  (b : ∀ (U : X.affineOpens) (n : ℤ), (modulePresheaf E).obj (op U.1) →ₗ[sectionRing X U.1]
    (modulePresheaf (M n)).obj (op U.1) →ₗ[sectionRing X U.1]
      (modulePresheaf (M (n + 2))).obj (op U.1))
  (hb : ∀ U n v w x, b U (n + 2) v (b U n w x) = b U (n + 2) w (b U n v x))
  (hres : ∀ (U : X.affineOpens) (s : Γ(X, U)) (n : ℤ) v x,
    (modulePresheaf (M (n + 2))).restrictₛₗ (homOfLE (X.basicOpen_le s)).op (b U n v x) =
      b ⟨X.basicOpen s, U.2.basicOpen s⟩ n
        ((modulePresheaf E).restrictₛₗ (homOfLE (X.basicOpen_le s)).op v)
        ((modulePresheaf (M n)).restrictₛₗ (homOfLE (X.basicOpen_le s)).op x))

/-- The action $\Gamma(U, M_n) \times \Gamma(U, \operatorname{Sym}(E)_i) \to \Gamma(U, M_m)$ over an
affine open subset $U$, for $E$ in degree two, given by the commuting operators of the sections of
$E$: the component of the action of $\operatorname{Sym}(\Gamma(U, E))$. -/
def symmetricAlgebraAct (n i m : ℤ) (U : X.affineOpens) :
    (M n).val.obj (op U.1) →+
      ((Scheme.Modules.symmetricAlgebra X E).doubledPiece i).val.obj (op U.1) →+
      (M m).val.obj (op U.1) where
  toFun x := (((SymmetricAlgebra.actComponent (b U) (hb U) n m).flip x) ∘ₗ
    doubledSections E U.2 i).toAddMonoidHom
  map_zero' := by ext y; simp
  map_add' x x' := by ext y; simp

/-- The definition of `symmetricAlgebraAct`. -/
theorem symmetricAlgebraAct_apply (n i m : ℤ) (U : X.affineOpens) (x) (y) :
    symmetricAlgebraAct E b hb n i m U x y =
      SymmetricAlgebra.actComponent (b U) (hb U) n m (doubledSections E U.2 i y) x := rfl

/-- The action `symmetricAlgebraAct` is linear in the section of $M_n$. -/
theorem symmetricAlgebraAct_smul_left (n i m : ℤ) (U : X.affineOpens) (r : sectionRing X U.1)
    (x : (modulePresheaf (M n)).obj (op U.1)) (y) :
    symmetricAlgebraAct E b hb n i m U (r • x) y =
      r • (show (modulePresheaf (M m)).obj (op U.1) from symmetricAlgebraAct E b hb n i m U x y) :=
  map_smul (SymmetricAlgebra.actComponent (b U) (hb U) n m (doubledSections E U.2 i y)) r x

/-- The action `symmetricAlgebraAct` is linear in the section of $\operatorname{Sym}(E)$. -/
theorem symmetricAlgebraAct_smul_right (n i m : ℤ) (U : X.affineOpens) (r : sectionRing X U.1) (x)
    (y : (modulePresheaf ((Scheme.Modules.symmetricAlgebra X E).doubledPiece i)).obj (op U.1)) :
    symmetricAlgebraAct E b hb n i m U x (r • y) =
      r • (show (modulePresheaf (M m)).obj (op U.1) from symmetricAlgebraAct E b hb n i m U x y) :=
  map_smul (((SymmetricAlgebra.actComponent (b U) (hb U) n m).flip x) ∘ₗ
    doubledSections E U.2 i) r y

include hres in
/-- The action `symmetricAlgebraAct` commutes with restriction to a principal open subset. -/
theorem symmetricAlgebraAct_res (n i m : ℤ) (U : X.affineOpens) (s : Γ(X, U)) (x y) :
    (M m).resSection (X.basicOpen_le s) (symmetricAlgebraAct E b hb n i m U x y) =
      symmetricAlgebraAct E b hb n i m ⟨X.basicOpen s, U.2.basicOpen s⟩
        ((M n).resSection (X.basicOpen_le s) x)
        (((Scheme.Modules.symmetricAlgebra X E).doubledPiece i).resSection
          (X.basicOpen_le s) y) := by
  refine Eq.trans ?_ (congrArg (fun a ↦ SymmetricAlgebra.actComponent (b ⟨X.basicOpen s, _⟩)
    (hb ⟨X.basicOpen s, _⟩) n m a ((M n).resSection (X.basicOpen_le s) x))
      (doubledSections_res E U.2 (U.2.basicOpen s) (X.basicOpen_le s) i y).symm)
  exact SymmetricAlgebra.map_actComponent
    ((X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).map (homOfLE (X.basicOpen_le s)).op).hom
    ((modulePresheaf E).restrictₛₗ (homOfLE (X.basicOpen_le s)).op)
    (fun n ↦ (modulePresheaf (M n)).restrictₛₗ (homOfLE (X.basicOpen_le s)).op)
    (b U) (hb U) (b ⟨X.basicOpen s, U.2.basicOpen s⟩) (hb ⟨X.basicOpen s, U.2.basicOpen s⟩)
    (hres U s) n m (doubledSections E U.2 i y) x

/-- The action `symmetricAlgebraAct` is associative. -/
theorem symmetricAlgebraAct_mul (n i j m l : ℤ) (h : n + i = m) (U : X.affineOpens) (x y z) :
    symmetricAlgebraAct E b hb m j l U (symmetricAlgebraAct E b hb n i m U x y) z =
      symmetricAlgebraAct E b hb n (i + j) l U x
        (((Scheme.Modules.symmetricAlgebra X E).doubledMul i j (i + j) rfl).app (op U.1) y z) := by
  refine Eq.trans ?_ (congrArg (fun a ↦ SymmetricAlgebra.actComponent (b U) (hb U) n l a x)
    (doubledSections_mul E U.2 i j _ rfl y z)).symm
  by_cases he : Even i
  · obtain ⟨i', hi⟩ := he
    exact SymmetricAlgebra.actComponent_mul (b U) (hb U) (i := i') (by lia)
      (doubledSections_mem E U.2 i' i (by lia) y) _ x
  · have h0 : doubledSections E U.2 i y = 0 :=
      LinearMap.congr_fun (doubledSections_of_not_even E U.2 i he) y
    refine (congrArg (fun a ↦ SymmetricAlgebra.actComponent (b U) (hb U) m l
      (doubledSections E U.2 j z) (SymmetricAlgebra.actComponent (b U) (hb U) n m a x)) h0).trans
      (Eq.trans ?_ (congrArg (fun a ↦ SymmetricAlgebra.actComponent (b U) (hb U) n l
        (a * doubledSections E U.2 j z) x) h0).symm)
    simp

/-- The graded module over $\operatorname{Sym}(E)$, with $E$ in degree two, whose pieces are the
$M_n$, defined by commuting operators on the affine open subsets.  Its version for sections of
modules on schemes is `AlgebraicGeometry.Scheme.Modules.gradedModuleOfSectionOperators`. -/
def gradedModuleOfOperators :
    SheafOfModules.GradedModule.{u, u, u} (Scheme.Modules.symmetricAlgebra X E).doubleDegrees :=
  SheafOfModules.GradedModule.ofAffineOpens (M := M)
    (A := (Scheme.Modules.symmetricAlgebra X E).doubleDegrees)
    (fun n i m _ U ↦ symmetricAlgebraAct E b hb n i m U)
    (fun n i m _ U r x y ↦ symmetricAlgebraAct_smul_left E b hb n i m U r x y)
    (fun n i m _ U r x y ↦ symmetricAlgebraAct_smul_right E b hb n i m U r x y)
    (fun n i m _ U s x y ↦ symmetricAlgebraAct_res E b hb hres n i m U s x y)
    (fun n i j m l h _ U x y z ↦
      symmetricAlgebraAct_mul E b hb n i j m l h U x y z)
    (fun n U x ↦
      (congrArg (fun a ↦ SymmetricAlgebra.actComponent (b U) (hb U) n n a x)
        (doubledSections_one E U.2)).trans (SymmetricAlgebra.actComponent_one (b U) (hb U) n x))

/-- The pieces of `gradedModuleOfOperators`. -/
theorem gradedModuleOfOperators_piece (n : ℤ) :
    (gradedModuleOfOperators E b hb hres).piece n = M n := rfl

/-- In `gradedModuleOfOperators` a section of $E$ acts by the given operator. -/
theorem gradedModuleOfOperators_smul_gen (n : ℤ) (U : X.affineOpens)
    (v : (modulePresheaf E).obj (op U.1)) (x : (M n).val.obj (op U.1)) :
    (gradedModuleOfOperators E b hb hres).smul n 2 (op U.1) x
      ((symmetricAlgebraGenTwo E).val.app (op U.1) v) = b U n v x := by
  refine (SheafOfModules.GradedModule.ofAffineOpens_smul _ _ _ _ _ _ n 2 U x _).trans ?_
  refine (symmetricAlgebraAct_apply E b hb n 2 (n + 2) U x _).trans ?_
  have h : doubledSections E U.2 2 ((symmetricAlgebraGenTwo E).val.app (op U.1) v) =
      SymmetricAlgebra.ι _ _ v := by
    refine (doubledSections_apply E U.2 1 2 rfl _).trans ?_
    refine Eq.trans (congrArg _ ?_) (symPieceSections_gen E U.2 v)
    exact (Scheme.Modules.symmetricAlgebra X E).doubledPieceIso_inv_hom_apply 1 2 rfl _ _
  rw [h]
  exact SymmetricAlgebra.actComponent_ι (b U) (hb U) n v x

/-- The action of `gradedModuleOfOperators` over an affine open subset, with the product in degree
$l$. -/
theorem gradedModuleOfOperators_smulSection {n l : ℤ} (U : X.affineOpens)
    (x : (M n).val.obj (op U.1)) (y) :
    (gradedModuleOfOperators E b hb hres).smulSection l x y =
      SymmetricAlgebra.actComponent (b U) (hb U) n l (doubledSections E U.2 (l - n) y) x :=
  SheafOfModules.GradedModule.smulSection_eq_of_smul_eq
    (M := gradedModuleOfOperators E b hb hres)
    (fun i l x y ↦ symmetricAlgebraAct E b hb n i l U x y)
    (fun i x y ↦ SheafOfModules.GradedModule.ofAffineOpens_smul _ _ _ _ _ _ n i U x y) x y

/-- Let the $M_n$ be quasi-coherent and $U$ an affine open subset such that each $\Gamma(U, M_n)$ is
a finite $\Gamma(U, \mathcal{O}_X)$-module.  If $\bigoplus_n \Gamma(U, M_n)$ is a finite module over
$\operatorname{Sym}(\Gamma(U, E))$, then finitely many homogeneous sections over $U$ generate
`gradedModuleOfOperators` over $U$. -/
theorem exists_generates_gradedModuleOfOperators (hM : ∀ n, (M n).IsQuasicoherent)
    (U : X.affineOpens)
    (hfin : ∀ n, Module.Finite (sectionRing X U.1) ((modulePresheaf (M n)).obj (op U.1)))
    (h :
      letI := SymmetricAlgebra.moduleOfCommute (SymmetricAlgebra.operatorEnd (b U))
        (SymmetricAlgebra.commute_operatorEnd (b U) (hb U))
      Module.Finite (SymmetricAlgebra (sectionRing X U.1) ((modulePresheaf E).obj (op U.1)))
        (⨁ n, (modulePresheaf (M n)).obj (op U.1))) :
    ∃ (r : ℕ) (d : Fin r → ℤ) (s : ∀ i, (M (d i)).val.obj (op U.1)),
      (gradedModuleOfOperators E b hb hres).Generates d s := by
  let := SymmetricAlgebra.moduleOfCommute (SymmetricAlgebra.operatorEnd (b U))
        (SymmetricAlgebra.commute_operatorEnd (b U) (hb U))
  have := SymmetricAlgebra.isScalarTower_moduleOfCommute (SymmetricAlgebra.operatorEnd (b U))
        (SymmetricAlgebra.commute_operatorEnd (b U) (hb U))
  obtain ⟨r, d, y, hy⟩ := SymmetricAlgebra.exists_homogeneous_span_eq_top
    (fun n ↦ b U n) (fun v n x ↦ (SymmetricAlgebra.moduleOfCommute_ι_smul _ _ v _).trans
      (SymmetricAlgebra.operatorEnd_of (b U) v n x))
  refine ⟨r, d, y,
    SheafOfModules.GradedModule.generates_of_combinationHom_surjective hM U.2 hfin fun k ↦
    LinearMap.range_eq_top.1 (eq_top_iff.2 ((hy k).ge.trans
      (SymmetricAlgebra.homogeneousSpan_le_iff.2 fun j m p z hp hk hz ↦ ?_)))⟩
  obtain ⟨c, hc⟩ := exists_doubledSections_eq E U.2 m (k - d j) (by lia) (a := p)
    (by rwa [SymPow.symmetricPowerInt_natCast])
  let P (i : Fin r) := (modulePresheaf ((Scheme.Modules.symmetricAlgebra X E).doubledPiece
    (k - d i))).obj (op U.1)
  refine ⟨Pi.single (M := fun i ↦ P i) j c, ?_⟩
  refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ j) h).trans ?_
  · refine (congrArg _ (Pi.single_eq_of_ne (M := fun i ↦ P i) hi c)).trans (map_zero _)
  · refine (congrArg _ (Pi.single_eq_same (M := fun i ↦ P i) j c)).trans ?_
    refine (gradedModuleOfOperators_smulSection E b hb hres U (y j) c).trans ?_
    rw [hc, SymmetricAlgebra.actComponent_apply]
    exact (congrArg (fun w : ⨁ n, (modulePresheaf (M n)).obj (op U.1) ↦ w k) hz.symm).trans
      (DirectSum.of_eq_same (β := fun n ↦ (modulePresheaf (M n)).obj (op U.1)) k z)

end Operators

namespace Scheme.Modules

variable {X : Scheme.{u}} (V : X.Modules)
  [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) V]
  {M : ℤ → X.Modules}
  (b : ∀ {U : X.Opens} (_ : IsAffineOpen U) (n : ℤ), Γ(V, U) →ₗ[Γ(X, U)] Γ(M n, U) →ₗ[Γ(X, U)]
    Γ(M (n + 2), U))
  (hb : ∀ {U : X.Opens} (hU : IsAffineOpen U) n v w x,
    b hU (n + 2) v (b hU n w x) = b hU (n + 2) w (b hU n v x))
  (hres : ∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (n : ℤ) v x,
    (M (n + 2)).presheaf.map (homOfLE (X.basicOpen_le s)).op (b hU n v x) =
      b (hU.basicOpen s) n (V.presheaf.map (homOfLE (X.basicOpen_le s)).op v)
        ((M n).presheaf.map (homOfLE (X.basicOpen_le s)).op x))

/-- The bilinear maps `b U n`, on the presheaves of `AlgebraicGeometry.modulePresheaf`. -/
def sectionOperator (U : X.affineOpens) (n : ℤ) : (modulePresheaf V).obj (op U.1)
    →ₗ[sectionRing X U.1] (modulePresheaf (M n)).obj (op U.1) →ₗ[sectionRing X U.1]
      (modulePresheaf (M (n + 2))).obj (op U.1) := b U.2 n

/-- **A graded module over a symmetric algebra from operators on the affine open subsets.**  Let $V$
be a quasi-coherent module and $M_n$, $n \in \mathbb{Z}$, modules on a scheme $X$.  For every affine
open subset $U$ and every $n$ let $\Gamma(U, V) \times \Gamma(U, M_n) \to \Gamma(U, M_{n+2})$ be
bilinear, such that the operators of the sections of $V$ commute and are compatible with the
restriction to principal open subsets.  Then the actions of $\operatorname{Sym}(\Gamma(U, V))$ which
they define glue to a graded module over $\operatorname{Sym}(V)$, with $V$ in degree two, whose
pieces are the $M_n$. -/
def gradedModuleOfSectionOperators : SheafOfModules.GradedModule.{u, u, u}
    (symmetricAlgebra X V).doubleDegrees :=
  gradedModuleOfOperators V (M := M) (sectionOperator V b) (fun U n v w x ↦ hb U.2 n v w x)
    (fun U s n v x ↦ hres U.2 s n v x)

/-- The pieces of `gradedModuleOfSectionOperators`. -/
theorem gradedModuleOfSectionOperators_piece (n : ℤ) :
    (gradedModuleOfSectionOperators V b hb hres).piece n = M n := rfl

/-- In `gradedModuleOfSectionOperators` a section of $V$ over an affine open subset acts by the
given operator. -/
theorem gradedModuleOfSectionOperators_smul_gen (n : ℤ) {U : X.Opens} (hU : IsAffineOpen U)
    (v : Γ(V, U)) (x : Γ(M n, U)) :
    (gradedModuleOfSectionOperators V b hb hres).smul n 2 (op U) x
      ((symmetricAlgebraGenTwo V).val.app (op U) v) = b hU n v x :=
  gradedModuleOfOperators_smul_gen V (sectionOperator V b) (fun U n v w x ↦ hb U.2 n v w x)
    (fun U s n v x ↦ hres U.2 s n v x) n ⟨U, hU⟩ v x

/-- Let the $M_n$ be quasi-coherent, $U$ an affine open subset such that each $\Gamma(U, M_n)$ is a
finite $\Gamma(U, \mathcal{O}_X)$-module, and $v_i \in \Gamma(U, V)$.  If
$\bigoplus_n \Gamma(U, M_n)$ is a finite module over the polynomial ring
$\Gamma(U, \mathcal{O}_X)[t_i]$, whose variables act by the operators of the $v_i$, then finitely
many homogeneous sections over $U$ generate `gradedModuleOfSectionOperators` over $U$: the action of
the polynomial ring factors through $\operatorname{Sym}(\Gamma(U, V))$. -/
theorem exists_generates_gradedModuleOfSectionOperators (hM : ∀ n, (M n).IsQuasicoherent)
    {U : X.Opens} (hU : IsAffineOpen U) (hfin : ∀ n, Module.Finite Γ(X, U) Γ(M n, U))
    {ι : Type*} (v : ι → Γ(V, U))
    (h :
      letI := MvPolynomial.moduleOfCommute
        (fun i ↦ SymmetricAlgebra.operatorEnd (fun n ↦ b hU n) (v i))
        (fun i j ↦ SymmetricAlgebra.commute_operatorEnd (fun n ↦ b hU n) (hb hU) (v i) (v j))
      Module.Finite (MvPolynomial ι Γ(X, U)) (⨁ n, Γ(M n, U))) :
    ∃ (r : ℕ) (d : Fin r → ℤ) (s : ∀ i, Γ(M (d i), U)),
      (gradedModuleOfSectionOperators V b hb hres).Generates (U := U) d s :=
  exists_generates_gradedModuleOfOperators V (M := M) (sectionOperator V b)
    (fun U n v w x ↦ hb U.2 n v w x) (fun U s n v x ↦ hres U.2 s n v x) hM ⟨U, hU⟩ hfin
    (SymmetricAlgebra.finite_moduleOfCommute_of_mvPolynomial _ _ v h)

end Scheme.Modules

end AlgebraicGeometry
