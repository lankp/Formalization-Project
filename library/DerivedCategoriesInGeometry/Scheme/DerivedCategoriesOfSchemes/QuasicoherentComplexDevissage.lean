/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/QuasicoherentComplexDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenPushforwardAdjunction
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismCohomology.Collapse
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor

/-!
# Dévissage on the derived category of quasi-coherent modules

Let `X` be a quasi-compact scheme with affine diagonal, and let `α : F ⟶ G` be a natural
transformation between two triangulated functors `D(QCoh(𝒪_X)) ⥤ D(𝓑)`. This file proves that
`α` is an isomorphism as soon as it is one at every complex `j_*𝒢^•`, where `j : U ⟶ X` is the
inclusion of an affine open and `𝒢^•` is a complex of quasi-coherent `𝒪_U`-modules.

This is the dévissage in the proof of [Stacks, Tag 0CRX]. Let `𝓕^•` be a complex of
quasi-coherent `𝒪_X`-modules, cover `X` by finitely many affine opens `U₁, …, Uₙ` and let
`c : 𝓕^• ⟶ j_*j^*𝓕^•` be the unit for `U = U₁`. The kernel and cokernel of `c` vanish on `U₁`,
and they vanish on every `Uᵢ` on which `𝓕^•` does; the two short exact sequences
`0 ⟶ Ker(c) ⟶ 𝓕^• ⟶ Im(c) ⟶ 0` and `0 ⟶ Im(c) ⟶ j_*j^*𝓕^• ⟶ Coker(c) ⟶ 0` give distinguished
triangles, and the property "`α` is invertible at every shift" has the two-out-of-three property
on distinguished triangles. An induction on the number of opens on which the complex does not yet
vanish ends at a complex vanishing on a cover, which is zero.

## Implementation notes

The two-out-of-three step does not ask `α` to commute with translation: it is the five lemma
applied, cohomology sheaf by cohomology sheaf, to the long exact sequences of the images of a
distinguished triangle under `F` and `G`, and the price is that the property carried by the
induction is invertibility of `α` at *every* shift of a complex.

## References

* [Stacks Project, Tag 0CRX](https://stacks.math.columbia.edu/tag/0CRX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.DerivedQCoh

/-! ### Vanishing of a module on the opens of a cover -/

section Vanishing

/-- A module on a scheme vanishes exactly when all of its modules of sections do. -/
theorem isZero_schemeModules_iff (X : Scheme.{u}) (M : X.Modules) :
    IsZero M ↔ ∀ V : X.Opens, IsZero Γ(M, V) := by
  constructor
  · intro h V
    let : ((Scheme.Modules.toPresheaf X) ⋙
        (evaluation _ _).obj (.op V)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    exact ((Scheme.Modules.toPresheaf X) ⋙ (evaluation _ _).obj (.op V)).map_isZero h
  · intro h
    apply (IsZero.iff_id_eq_zero M).2
    apply Scheme.Modules.hom_ext
    intro V
    exact (h V).eq_of_src _ _

/-- The restriction of a module to an open `U` vanishes exactly when its sections over every open
contained in `U` do. -/
theorem isZero_restrict_iff {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    IsZero (M.restrict U.ι) ↔ ∀ V : X.Opens, V ≤ U → IsZero Γ(M, V) := by
  rw [isZero_schemeModules_iff]
  constructor
  · intro h V hV
    have := (h (U.ι ⁻¹ᵁ V)).of_iso (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).symm
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_of_le_right hV] using this
  · intro h V
    refine (h _ ?_).of_iso (M.restrictAppIso U.ι V)
    simpa using U.ι.image_le_opensRange V

/-- A module vanishing on every open of a cover vanishes. -/
theorem isZero_schemeModules_of_cover {X : Scheme.{u}} (M : X.Modules)
    {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsZero (M.restrict (U i).ι)) : IsZero M := by
  apply (isZero_schemeModules_iff X M).2
  intro V
  apply (IsZero.iff_id_eq_zero _).2
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  apply M.isSheaf.section_ext
  intro x hx
  have hxU : x ∈ iSup U := by
    rw [hU]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
  refine ⟨V ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  simpa using ConcreteCategory.congr_hom
    (((isZero_restrict_iff M (U i)).1 (h i) (V ⊓ U i) inf_le_right).eq_of_src (𝟙 _) 0)
    (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op s)

end Vanishing

/-! ### Two out of three, at every shift -/

/-- An exact functor carrying a morphism to an isomorphism kills its kernel and its cokernel. -/
lemma isZero_map_kernel_cokernel_of_isIso
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : A} (c : K ⟶ L) [IsIso (F.map c)] :
    IsZero (F.obj (kernel c)) ∧ IsZero (F.obj (cokernel c)) :=
  ⟨(isZero_kernel_of_mono (F.map c)).of_iso (PreservesKernel.iso F c),
    (isZero_cokernel_of_epi (F.map c)).of_iso (PreservesCokernel.iso F c)⟩

end DCAG.DerivedQCoh

end
