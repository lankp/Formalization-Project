/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Operations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.Affine
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Operations on relatively finitely presented modules

## References

* [Stacks Project, Tag 09TC](https://stacks.math.columbia.edu/tag/09TC)
* [Stacks Project, Tag 09TD](https://stacks.math.columbia.edu/tag/09TD)
* [Stacks Project, Tag 09TE](https://stacks.math.columbia.edu/tag/09TE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- An epimorphism of quasi-coherent modules is surjective on the sections over an affine open. -/
theorem epi_app_of_isAffineOpen {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (φ.app U) := by
  let f := hU.fromSpec
  let φ₂ := (Scheme.Modules.restrictFunctor f).map φ
  let P := SheafOfModules.isQuasicoherent (Spec (CommRingCat.of Γ(X, U))).ringCatSheaf
  let qM : P.FullSubcategory := ⟨M.restrict f, by infer_instance⟩
  let qN : P.FullSubcategory := ⟨N.restrict f, by infer_instance⟩
  let φq : qM ⟶ qN := ⟨φ₂⟩
  have : Epi φq := ⟨fun _ _ hab ↦
    ObjectProperty.hom_ext _ ((cancel_epi φ₂).mp (congrArg (fun k ↦ k.hom) hab))⟩
  have hEpiΓ :
      Epi ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of Γ(X, U))).inverse.map φq) :=
    inferInstance
  have hs₂ : Function.Surjective (φ₂.app ⊤) := by
    have h := (ModuleCat.epi_iff_surjective _).mp hEpiΓ
    change Function.Surjective (φ₂.app ⊤) at h
    exact h
  have hnat : φ₂.app ⊤ ≫ (N.restrictAppIso f ⊤).hom =
      (M.restrictAppIso f ⊤).hom ≫ φ.app (f ''ᵁ ⊤) := by
    ext x
    rfl
  rw [← show f ''ᵁ ⊤ = U by simp [f]]
  intro y
  obtain ⟨x, hx⟩ := hs₂ ((N.restrictAppIso f ⊤).inv y)
  refine ⟨(M.restrictAppIso f ⊤).hom x, ?_⟩
  have h := congrArg (fun q ↦ q x) hnat
  change (N.restrictAppIso f ⊤).hom (φ₂.app ⊤ x) =
    φ.app (f ''ᵁ ⊤) ((M.restrictAppIso f ⊤).hom x) at h
  rw [← h, hx]
  simp

noncomputable section

end

end AlgebraicGeometry
