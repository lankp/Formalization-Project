/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Operations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentationRel.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.Affine
public import Preliminaries.Tags.StacksAttribute

/-!
# Operations preserving relative finite presentation

Relative finite presentation of a quasi-coherent module passes through a locally finitely
presented intermediate scheme, is inherited by the middle term of a short exact sequence whose
end terms have it, is inherited by the quotient term of a short exact sequence whose middle term
has it and whose sub-term is of finite type, and is inherited by each summand of a direct sum
that has it.

## Implementation notes

Relative finite presentation is `AlgebraicGeometry.IsFinitelyPresentedRelative` for the
structure morphisms involved; the composition statement uses their categorical composite. The
locally finite type morphism and short exact sequence are packaged in
`AlgebraicGeometry.RelativeFinitePresentationExactSequenceSituation`, whose sequence objects
correspond to the left, middle, and right modules in the source.

The direct sum is the categorical biproduct in the category of sheaves of modules. The two
conclusions of tag 09TE are stated separately so they can be applied independently. Its locally
finite type and quasi-coherence assumptions are unnecessary for the relative finite-presentation
condition: at each affine open, sections of a finite biproduct split, and relative finite
presentation descends to each factor.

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

private theorem epi_app_of_isAffineOpen {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (φ.app U) := by
  let f := hU.fromSpec
  let φ₂ := (Scheme.Modules.restrictFunctor f).map φ
  let P := SheafOfModules.isQuasicoherent (Spec (CommRingCat.of Γ(X, U))).ringCatSheaf
  let qM : P.FullSubcategory := ⟨M.restrict f, by infer_instance⟩
  let qN : P.FullSubcategory := ⟨N.restrict f, by infer_instance⟩
  let φq : qM ⟶ qN := ⟨φ₂⟩
  have : Epi φq := ⟨fun _ _ hab =>
    ObjectProperty.hom_ext _ ((cancel_epi φ₂).mp (congrArg (fun k => k.hom) hab))⟩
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
  have h := congrArg (fun q => q x) hnat
  change (N.restrictAppIso f ⊤).hom (φ₂.app ⊤ x) =
    φ.app (f ''ᵁ ⊤) ((M.restrictAppIso f ⊤).hom x) at h
  rw [← h, hx]
  simp

noncomputable section

end

end AlgebraicGeometry
