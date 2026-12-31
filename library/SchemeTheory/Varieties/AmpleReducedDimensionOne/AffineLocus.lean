/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/AffineLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Finite
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Components
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# Affine nonvanishing loci on a reduced scheme with a closed cover

An open subset of a reduced scheme is affine if its preimages in the members of a finite closed
cover are affine. The nonvanishing locus of a section is compatible with pullback.

## Main results

The elided prefix is `DCAG.AmpleReducedDimensionOne`.

* `preimage_nonvanishingOpen_eq_of_iso`: the preimage of a nonvanishing locus is the nonvanishing
  locus of the pullback of the section.
* `isAffineOpen_of_isAffineOpen_preimage`: affineness of an open subset covered by finitely many
  closed subschemes.
* `isAffineOpen_of_isAffineOpen_preimage_of_subset_range`: affineness of an open subset contained in
  one closed subscheme.
* `isAffineOpen_of_isAffineOpen_preimage_components`: affineness is checked on the irreducible
  components of a reduced Noetherian scheme.

## References

* [EGA, II 6.7.3]
* [Stacks, Tag 09NL]
* [Stacks, Tag 09NX]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AmpleReducedDimensionOne

/-- A global section of a sheaf of modules is determined by its value on the whole space. -/
theorem sections_eq_of_eval_top {Y : RingedSpace.{u, u}}
    {A : _root_.SheafOfModules.{u} (structureSheafRing Y)} {u v : A.sections}
    (h : u.eval (op ⊤) = v.eval (op ⊤)) : u = v := by
  rw [← sectionsOfTop_eval_top_self A u, ← sectionsOfTop_eval_top_self A v, h]

/-! ### The preimage of a nonvanishing locus -/

variable {X : Scheme.{u}}

/-- Let an isomorphism from the pullback of `M` to `N` map the pullback of a section `t` to `v`.
Then the preimage of the nonvanishing locus of `t` is the nonvanishing locus of `v`. -/
theorem preimage_nonvanishingOpen_eq_of_iso
    {Z : Scheme.{u}} (f : Z ⟶ X) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (t : M.sections) (N : Z.Modules)
    [DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 N]
    (v : N.sections)
    (e : (modulePullback f.toLRSHom.toShHom).obj M ≅ N)
    (hev : e.hom.val.app (op ⊤)
        (((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app M).val.app (op ⊤)
          (t.eval (op ⊤))) = v.eval (op ⊤)) :
    f ⁻¹ᵁ nonvanishingOpen (X := X.toRingedSpace) M t
      = nonvanishingOpen (X := Z.toRingedSpace) N v := by
  have hMs : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M := ‹_›
  have hpull : DCAG.SheafOfModules.IsInvertible Z.presheaf
      (structureSheafRing Z.toRingedSpace).property
      ((modulePullback f.toLRSHom.toShHom).obj M) :=
    @DCAG.RingedSpace.modulePullback_isInvertible Z.toRingedSpace X.toRingedSpace
      f.toLRSHom.toShHom M hMs
  have h1 : (modulePullbackSection f.toLRSHom M t).eval (op ⊤) =
      ((modulePullbackPushforwardAdjunction f.toLRSHom.toShHom).unit.app M).val.app (op ⊤)
        (t.eval (op ⊤)) :=
    modulePullbackSection_eval_top f.toLRSHom M t
  have hsec : _root_.SheafOfModules.sectionsMap e.hom
      (modulePullbackSection f.toLRSHom M t) = v :=
    sections_eq_of_eval_top (by
      rw [show (_root_.SheafOfModules.sectionsMap e.hom
            (modulePullbackSection f.toLRSHom M t)).eval (op ⊤)
          = e.hom.val.app (op ⊤)
            ((modulePullbackSection f.toLRSHom M t).eval (op ⊤)) from rfl, h1]
      exact hev)
  rw [DCAG.SheafOfModules.preimage_nonvanishingOpen f M t, ← hsec]
  exact (nonvanishingOpen_sectionsMap (X := Z.toRingedSpace) e _).symm

/-! ### Affineness from a closed cover of the open -/

/-- Let finitely many closed subschemes of a reduced scheme cover an open subset `U`. If the
preimages of `U` in them are affine, then `U` is affine. -/
theorem isAffineOpen_of_isAffineOpen_preimage [AlgebraicGeometry.IsReduced X]
    {ι : Type*} [Finite ι] {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X)
    [∀ i, IsClosedImmersion (f i)] (U : X.Opens)
    (hcov : (U : Set X) ⊆ ⋃ i, Set.range (f i).base)
    (haff : ∀ i, IsAffineOpen (f i ⁻¹ᵁ U)) : IsAffineOpen U := by
  have haff' : ∀ i, IsAffine (f i ⁻¹ᵁ U).toScheme := haff
  refine DCAG.AffineClosedUnion.isAffine_of_isClosedImmersion_iUnion
    (X := U.toScheme) (fun i ↦ f i ∣_ U) ?_
  refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp (hcov y.2)
  refine ⟨i, ⟨z, ?_⟩, Subtype.ext ?_⟩
  · change (f i) z ∈ U
    rw [hz]; exact y.2
  · exact (morphismRestrict_base_coe (f i) U _).trans hz

/-- Let a closed subscheme of a reduced scheme contain an open subset `U`. If the preimage of `U` is
affine, then `U` is affine. -/
theorem isAffineOpen_of_isAffineOpen_preimage_of_subset_range [AlgebraicGeometry.IsReduced X]
    {Z : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f] (U : X.Opens)
    (hU : (U : Set X) ⊆ Set.range f.base) (haff : IsAffineOpen (f ⁻¹ᵁ U)) : IsAffineOpen U :=
  isAffineOpen_of_isAffineOpen_preimage (ι := Unit) (fun _ ↦ f) U
    (hU.trans (Set.subset_iUnion (fun _ : Unit ↦ Set.range f.base) ())) fun _ ↦ haff

variable (X) in
/-- An open subset of a reduced Noetherian scheme is affine if its preimages in the irreducible
components are affine. -/
@[ega "II 6.7.3" "Sufficiency direction"]
theorem isAffineOpen_of_isAffineOpen_preimage_components [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsReduced X] (U : X.Opens)
    (haff : ∀ C : irreducibleComponents (X : Type u), IsAffineOpen (componentι X C ⁻¹ᵁ U)) :
    IsAffineOpen U := by
  have : Finite (irreducibleComponents (X : Type u)) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  refine isAffineOpen_of_isAffineOpen_preimage (componentι X) U (fun x _ ↦ ?_) haff
  obtain ⟨C, z, hz⟩ := exists_componentι_eq X x
  exact Set.mem_iUnion.mpr ⟨C, z, hz⟩

end DCAG.AmpleReducedDimensionOne
