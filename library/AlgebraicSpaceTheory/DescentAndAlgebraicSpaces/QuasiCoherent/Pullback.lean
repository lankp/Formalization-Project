/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DescentData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc

/-!
# The canonical comparison of two pullbacks of a module

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.canonicalComparison`: for `a ≫ p = b ≫ q`, the
  isomorphism `a^*p^*M ≅ b^*q^*M`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.canonicalComparison_eq`: the comparison as a
  composition.

## References

* [Stacks, Tag 04W5]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The canonical comparison of the two inverse images of a module `M` on `A` along two morphisms
`a : P ⟶ Q` and `b : P ⟶ R` out of one space whose composites to `A` agree: the two iterated
inverse images are both identified with the inverse image along the common composite. -/
def canonicalComparison {A P Q R : AlgebraicSpaces B S hS} (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    (modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M) ≅
      (modulePullback B S hS b).obj ((modulePullback B S hS fj).obj M) :=
  (pullbackComparison B S hS a fi (a ≫ fi) rfl M).symm ≪≫
    eqToIso (congrArg (fun q : P ⟶ A ↦ (modulePullback B S hS q).obj M) h) ≪≫
    pullbackComparison B S hS b fj (b ≫ fj) rfl M

/-- At the composite itself, the comparison `pullbackComparison` of an inverse image with an
iterated inverse image is the inverse of `modulePullbackCompIso` ([Stacks, Tag 03LU]). -/
theorem pullbackComparison_rfl {A P T : AlgebraicSpaces B S hS} (g : T ⟶ P) (p : P ⟶ A)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    pullbackComparison B S hS g p (g ≫ p) rfl M =
      ((modulePullbackCompIso B S hS g p).app M).symm := by
  apply Iso.ext
  simp only [pullbackComparison, Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp, Iso.app_inv]

/-- The canonical comparison, written out through the comparisons `modulePullbackCompIso` of
iterated inverse images ([Stacks, Tag 03LU]). -/
theorem canonicalComparison_eq {A P Q R : AlgebraicSpaces B S hS} (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    canonicalComparison a b fi fj h M =
      (modulePullbackCompIso B S hS a fi).app M ≪≫
        eqToIso (congrArg (fun q : P ⟶ A ↦ (modulePullback B S hS q).obj M) h) ≪≫
        ((modulePullbackCompIso B S hS b fj).app M).symm := by
  rw [canonicalComparison, pullbackComparison_rfl, pullbackComparison_rfl, Iso.symm_symm_eq]

/-- Transporting the inverse image of a module along an equality of morphisms commutes with the
comparison of iterated inverse images. -/
theorem modulePullbackCompIso_eqToIso {A P T : AlgebraicSpaces B S hS} (g : T ⟶ P)
    {p q : P ⟶ A} (h : p = q) (M : Modules.{u, u} B S hS A.1 A.2) :
    ((modulePullbackCompIso B S hS g p).app M).symm ≪≫
        (modulePullback B S hS g).mapIso
          (eqToIso (congrArg (fun r : P ⟶ A ↦ (modulePullback B S hS r).obj M) h)) ≪≫
        (modulePullbackCompIso B S hS g q).app M =
      eqToIso (congrArg (fun r : P ⟶ A ↦ (modulePullback B S hS (g ≫ r)).obj M) h) := by
  cases h
  apply Iso.ext
  simp

/-- The inverse image along `v` of the comparison of iterated inverse images along `a` and `fi`,
read through the comparisons for `v`. -/
theorem modulePullback_mapIso_compIso
    {A P Q T : AlgebraicSpaces B S hS} (v : T ⟶ P) (a : P ⟶ Q) (fi : Q ⟶ A)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    (modulePullback B S hS v).mapIso ((modulePullbackCompIso B S hS a fi).app M) =
      (modulePullbackCompIso B S hS v a).app ((modulePullback B S hS fi).obj M) ≪≫
        (modulePullbackCompIso B S hS (v ≫ a) fi).app M ≪≫
        ((modulePullbackCompIso B S hS v (a ≫ fi)).app M).symm := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_inv]
  rw [← Category.assoc, ← modulePullbackCompIso_hom_app_assoc B S hS v a fi M]
  simp

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
