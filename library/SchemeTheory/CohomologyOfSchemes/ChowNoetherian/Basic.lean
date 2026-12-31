/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Gluing
public import SchemeTheory.ConstructionsOfSchemes.ChowNoetherian.RelativeProduct
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.NonvanishingEq
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.ProductFamilyTwist.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Monomorphism
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.PropertiesOfSchemes.ChowNoetherian.DenseAffineCover
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionDivision.Pullback
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist
public import SchemeTheory.Varieties.ProjectiveSpaceSections.Preimage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Chow's lemma over a Noetherian base

Let `f : X ⟶ S` be a separated morphism of finite type to a Noetherian scheme.  There are a proper
surjective morphism `π : X' ⟶ X`, an isomorphism over a dense open of `X`, and an immersion over `S`
of `X'` into a projective space over `S`.

## Main definitions

* `AlgebraicGeometry.HasDenseChowModification`: the property of a morphism that such `π` and such an
  immersion exist.

## Main results

* `AlgebraicGeometry.hasDenseChowModification`: Chow's lemma.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- There are a proper surjective morphism `π : X' ⟶ X`, an isomorphism over a dense open of `X`,
and an immersion over `S` of `X'` into a projective space over `S`. -/
def HasDenseChowModification (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (X' : Scheme.{u}) (π : X' ⟶ X) (i : X' ⟶ ProjectiveSpace n S) (U : X.Opens),
    IsProper π ∧ Surjective π ∧ IsImmersion i ∧ π ≫ f = i ≫ (ProjectiveSpace n S ↘ S) ∧
      Dense (U : Set X) ∧ IsIso (π ∣_ U)

/-- The conclusion of Chow's lemma without the dense open. -/
theorem HasDenseChowModification.hasChowModification {f : X ⟶ S}
    (h : HasDenseChowModification f) : HasChowModification f := by
  obtain ⟨n, X', π, i, U, hπ, hsurj, himm, hcomm, -, -⟩ := h
  exact ⟨n, X', π, i, hπ, hsurj, himm, hcomm⟩

/-- A quasi-compact open of a locally Noetherian scheme is a Noetherian space. -/
private theorem noetherianSpace_of_compactSpace [IsLocallyNoetherian X] (U : X.Opens)
    [CompactSpace U] :
    NoetherianSpace U.toScheme :=
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : CompactSpace U.toScheme := ‹CompactSpace U›
  have : IsNoetherian U.toScheme := ⟨⟩
  IsNoetherian.noetherianSpace

/-- Let `U` be a quasi-compact open of `X` contained in the affine opens `V i` of a finite nonempty
family.  There are a closed subscheme `P` of a projective space over `S` and an immersion of `U`
into `P` such that the scheme-theoretic image of `U` contains, for every `i`, an open subscheme
which contains `U` and is proper over `V i`. -/
private theorem exists_projective_charts (f : X ⟶ S) [LocallyOfFiniteType f] [IsLocallyNoetherian X]
    (U : X.Opens) [CompactSpace U] {I : Type u} [Finite I] [Nonempty I] (V : I → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hUV : ∀ i, U ≤ V i) :
    ∃ (N : ℕ) (P : Scheme.{u}) (c : P ⟶ ProjectiveSpace N S) (a : U.toScheme ⟶ P),
      IsClosedImmersion c ∧ IsImmersion a ∧ ∀ i, ∃ (W : Scheme.{u}) (e : W ⟶ a.image)
        (p : W ⟶ (V i).toScheme) (s : U.toScheme ⟶ W), IsOpenImmersion e ∧ IsProper p ∧
          s ≫ e = a.toImage ∧ s ≫ p = X.homOfLE (hUV i) ∧
            e ≫ a.imageι ≫ c ≫ (ProjectiveSpace N S ↘ S) = p ≫ (V i).ι ≫ f := by
  have : NoetherianSpace U.toScheme := noetherianSpace_of_compactSpace U
  have (i : I) : IsAffine (V i).toScheme := hV i
  have (i : I) : NoetherianSpace (V i).toScheme := noetherianSpace_of_compactSpace (V i)
  choose n j hj hjf using fun i => exists_immersion_projectiveSpace ((V i).ι ≫ f)
  obtain ⟨P, q, N, c, a, hc, rfl, ha, -, hr⟩ :=
    exists_chartEnvelope_of_finite (f := U.ι ≫ f) n (fun i => X.homOfLE (hUV i) ≫ j i)
      (fun i => have := hj i; inferInstance) fun i => by
        rw [Category.assoc, hjf, Scheme.homOfLE_ι_assoc]
  refine ⟨N, P, c, a, hc, ha, fun i => ?_⟩
  have := hj i
  obtain ⟨r, hrq, har⟩ := hr i
  exact exists_chart_of_image f _ U (V i) (hUV i) a (n i) (j i) (hjf i) r hrq har

/-- An affine scheme locally of finite type over `S` is immersed in a projective space over `S`. -/
private theorem hasDenseChowModification_of_isAffine (f : X ⟶ S) [IsAffine X]
    [LocallyOfFiniteType f] : HasDenseChowModification f := by
  obtain ⟨m, e, he, hef⟩ := exists_immersion_projectiveSpace f
  exact ⟨m, X, 𝟙 X, e, ⊤, inferInstance, ⟨fun x => ⟨x, rfl⟩⟩, he,
    by rw [Category.id_comp, hef], by simp, inferInstance⟩

/-- **Stacks 0200.** (Chow's lemma)  Let `f : X ⟶ S` be a separated morphism of finite type to a
Noetherian scheme.  There are a proper surjective morphism `π : X' ⟶ X`, an isomorphism over a dense
open of `X`, and an immersion over `S` of `X'` into a projective space over `S`. -/
@[stacks 0200,
  sga "4 XVII 7.0.6" "Noetherian base",
  sga "4 XII 7.1" "Noetherian case",
  ega "II 5.6.1" "(a); (i),(ii)", sga "4½ Arcata 3.4.3" "Chow's lemma step"]
theorem hasDenseChowModification (f : X ⟶ S) [IsNoetherian S] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] : HasDenseChowModification f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian X := ⟨⟩
  obtain ⟨F, U, hAffine, hcover, hUF, hdense⟩ := exists_finite_dense_affine_open_cover (X := X)
  rcases F.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · have : IsEmpty X := ⟨fun x => by simpa using hcover x⟩
    exact hasDenseChowModification_of_isAffine f
  let I := {V : X.Opens // V ∈ F}
  have : Nonempty I := ⟨⟨V₀, hV₀⟩⟩
  have : NoetherianSpace X := IsNoetherian.noetherianSpace
  have : CompactSpace U := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have : NoetherianSpace U.toScheme := noetherianSpace_of_compactSpace U
  obtain ⟨N, P, c, a, hc, ha, hW⟩ := exists_projective_charts f U (fun V : I => V.val)
    (fun V => hAffine V.val V.property) fun V => hUF V.val V.property
  choose W k p s hk hp hsk hsp hkf using hW
  have := a.isSchemeTheoreticallyDominant_toImage
  obtain ⟨Y, i, π, t, hi, hπ, hiq, -, htπ, hiso⟩ :=
    exists_modification_of_dense_charts f (a.imageι ≫ c ≫ (ProjectiveSpace N S ↘ S)) U a.toImage
      (fun V : I => V.val) (fun x => (hcover x).elim fun V hV => ⟨⟨V, hV.1⟩, hV.2⟩)
      (fun V => hUF V.val V.property) W k p s hsk hsp hkf
  exact ⟨N, Y, π, i ≫ a.imageι ≫ c, U, hπ,
    surjective_of_isProper_of_dense_section π U t htπ hdense, inferInstance,
    by simpa using hiq.symm,
    hdense, hiso⟩

/-- Let `f : X ⟶ S` be a separated morphism of finite type to a Noetherian scheme.  There are a
proper surjective morphism `π : X' ⟶ X` and an immersion over `S` of `X'` into a projective space
over `S`. -/
theorem hasChowModification (f : X ⟶ S) [IsNoetherian S] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] : HasChowModification f :=
  (hasDenseChowModification f).hasChowModification

end AlgebraicGeometry

end
