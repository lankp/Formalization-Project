/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulRegularRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularExtPushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularNormalExteriorPushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularNormalRank
public import Preliminaries.CohomologyOfSheaves.LocallyConcentratedFormality
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.Divisors.SmoothTargetPermanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Affine
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
import Preliminaries.Tags.StacksAttribute

/-!
# The twisted inverse image of `𝒪_Y` along a Koszul-regular closed immersion

Let `Y` be a quasi-compact and quasi-separated scheme, `i : X ⟶ Y` a Koszul-regular closed immersion
with normal sheaf `𝒩` of rank `r`, and `a` the right adjoint of `Ri_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.
Then `a(𝒪_Y) ≅ ⋀^r 𝒩 [-r]`.

## Main results

* `DCAG.Duality.KoszulRegular.nonempty_normalExteriorComplex_iso_rightAdjoint_structureSheaf`: for a
  Koszul-regular closed immersion `a(𝒪_Y)` is the top exterior power of the normal sheaf, in the
  degree of its rank ([Stacks, Tag 0BR0]).

## References

* [Stacks Project, Tag 0BR0](https://stacks.math.columbia.edu/tag/0BR0)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0BQZ](https://stacks.math.columbia.edu/tag/0BQZ)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules

universe u

namespace DCAG.Duality.KoszulRegular

open DCAG.AlgebraicGeometry.RegularIdealSheaf

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]

/-- A sheaf of modules on `X` whose stalks vanish on an open `V` is zero on the slice site
over `V`. -/
private theorem isZero_overFunctor_of_stalk_isZero {V : Opens X.carrier}
    {M : SheafOfModules (structureSheaf X.toRingedSpace.sheaf)}
    (h : ∀ x ∈ V, IsZero (TopCat.Presheaf.stalk (X := X.carrier) M.val.presheaf x)) :
    IsZero ((SheafOfModules.overFunctor (structureSheaf X.toRingedSpace.sheaf) V).obj M) :=
  isZero_overFunctor_of_isZero_jStar (Y := X.toRingedSpace)
    (ExtensionByZeroModules.isZero_jStar_obj_of_isZero_stalk _ _ _ h)

/-- The degree-`k` term of `⋀^r 𝒩 [-r]` vanishes on the rank-`n` locus for `k ≠ n`: it is
extended by zero from the rank-`k` locus, which is disjoint from the rank-`n` locus. -/
theorem isZero_overFunctor_normalExteriorTerm (hi : IsKoszulRegularImmersion i) {n k : ℤ}
    (hkn : k ≠ n) :
    IsZero ((SheafOfModules.overFunctor (structureSheaf X.toRingedSpace.sheaf)
      (normalRankLocus i hi n)).obj (normalExteriorTerm i hi k)) :=
  isZero_overFunctor_of_stalk_isZero fun x hx ↦
    isZero_stalk_jShriek _ _ _ x fun hx' ↦ hkn (hx'.symm.trans hx)

/-- The rank loci of the normal sheaf of a Koszul-regular immersion cover `X`. -/
private theorem iSup_normalRankLocus_eq_top (hi : IsKoszulRegularImmersion i) :
    (⨆ n : ℤ, normalRankLocus i hi n) = ⊤ :=
  top_le_iff.mp fun _ _ ↦ Opens.mem_iSup.mpr ⟨_, rfl⟩

/-- For a K-injective resolution `J` of `𝒪_Y`, the `n`-th cohomology sheaf of `ℰom(𝒪_X, J)` is the
degree-`n` term of `⋀^r 𝒩 [-r]`. -/
private theorem nonempty_homology_iso_normalExteriorTerm (hi : IsKoszulRegularImmersion i)
    {J : CochainComplex (SheafOfModules.{u}
      (structureSheafRing (DCAG.Duality.closedQuotient i).X)) ℤ}
    (s : structureComplex i ⟶ J) [J.IsKInjective] [QuasiIso s] (n : ℤ) :
    Nonempty ((((DCAG.Duality.closedQuotient i).sheafHomExactSupport.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj J).homology n ≅ normalExteriorTerm i hi n) := by
  obtain ⟨A, ι, hA, hiso⟩ := exists_exteriorAlgebra_pushforward_iso i
  obtain ⟨f1⟩ := nonempty_pushforward_homology_iso_extInto i s n
  obtain ⟨f3⟩ := hiso n
  exact ⟨(modulePushforward (DCAG.Duality.closedQuotient i).i).preimageIso
    (f1 ≪≫ extIsoRankExteriorTerm (definingIdealOfHom i)
        (isKoszulRegularIdealSheaf_definingIdealOfHom i hi) A ι hA n ≪≫
      (ExtensionByZeroModules.jShriek _ _).mapIso ((jStar _ _).mapIso f3) ≪≫
      (pushforwardExtensionByZeroIso i _ _
        (preimage_rankLocus_definingIdealOfHom i hi n) _).symm)⟩

/-- A complex of `𝒪_X`-modules whose cohomology sheaves are the terms of `⋀^r 𝒩 [-r]` is isomorphic
to `⋀^r 𝒩 [-r]` in the derived category. -/
private theorem nonempty_iso_normalExteriorComplex_of_homology (hi : IsKoszulRegularImmersion i)
    (C : CochainComplex (SheafOfModules.{u} (structureSheaf X.toRingedSpace.sheaf)) ℤ)
    (eH : ∀ n : ℤ, Nonempty (C.homology n ≅ normalExteriorTerm i hi n)) :
    Nonempty (DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj (normalExteriorComplex i hi)) := by
  have hH : ∀ (n k : ℤ), k ≠ n → IsZero ((SheafOfModules.overFunctor
      (structureSheaf X.toRingedSpace.sheaf) (normalRankLocus i hi n)).obj (C.homology k)) :=
    fun n k hkn ↦ (isZero_overFunctor_normalExteriorTerm i hi hkn).of_iso
      ((SheafOfModules.overFunctor _ _).mapIso (eH k).some)
  have hX : ∀ (n m k : ℤ), n ≠ m → IsZero ((SheafOfModules.overFunctor
      (structureSheaf X.toRingedSpace.sheaf)
        (normalRankLocus i hi n ⊓ normalRankLocus i hi m)).obj (C.X k)) :=
    fun n m k hnm ↦ isZero_overFunctor_of_stalk_isZero fun x hx ↦
      (hnm (hx.1.symm.trans hx.2)).elim
  obtain ⟨e⟩ := DCAG.SheafOfModules.nonempty_iso_zeroDifferentialComplex_homology_of_cover
    (structureSheaf X.toRingedSpace.sheaf) C (normalRankLocus i hi)
    (iSup_normalRankLocus_eq_top i hi) (fun n ↦ n) hH hX
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso (zeroDifferentialComplexIsoOfIso (Y := X.toRingedSpace)
    fun n ↦ (eH n).some)⟩

/-- Stacks Project, Tag 0BR0. Let `Y` be a quasi-compact and quasi-separated scheme, let `i : X ⟶ Y`
be a Koszul-regular closed immersion, and let `a` be the right adjoint of
`Ri_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. Then there is an isomorphism

`⋀^r 𝒩 [-r] ≅ a(𝒪_Y)`,

where `𝒩 = 𝓗om_{𝒪_X}(𝒞_{X/Y}, 𝒪_X)` is the normal sheaf of `i` (`DCAG.Divisors.normalSheaf`)
and `r` is its rank, a locally constant function on `X` (`normalRank`). Since `r` is only locally
constant, `⋀^r 𝒩 [-r]` is the complex with zero differential whose degree-`n` term is `⋀ⁿ𝒩` on
the open and closed locus where `r = n`, extended by zero (`normalExteriorComplex`): on that locus
it is `⋀ⁿ𝒩[-n]`. -/
@[stacks 0BR0]
theorem nonempty_normalExteriorComplex_iso_rightAdjoint_structureSheaf
    [CompactSpace Y] [QuasiSeparatedSpace Y] (hi : IsKoszulRegularImmersion i)
    (a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X)
    (adj : DerivedPushforward.qcqsRestrictedDerivedPushforward i ⊣ a) :
    Nonempty ((DerivedCategory.Q (C := X.Modules)).obj (normalExteriorComplex i hi) ≅
      (a.obj (DerivedPushforward.derivedStructureSheaf Y)).obj) := by
  have hpc : PseudoCoherent i := by
    have := perfect_of_isKoszulRegularImmersion i hi
    infer_instance
  -- [Stacks, Tag 0A9X]: `a(𝒪_Y) = R ℰom(𝒪_X, 𝒪_Y)`
  obtain ⟨e⟩ := LocallySmall.isDerivedSheafHomRightAdjoint_of_isClosedImmersion i hpc a adj
  let e1 := e.app ⟨DerivedPushforward.derivedStructureSheaf Y, ⟨0, fun n hn ↦
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ n hn.ne).of_iso
      ((DerivedCategory.homologyFunctor Y.Modules n).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app _) ≪≫
        (DerivedCategory.homologyFunctorFactors Y.Modules n).app _)⟩⟩
  -- a K-injective resolution of `𝒪_Y`, and the model `ℰom(𝒪_X, J)` of `R ℰom(𝒪_X, 𝒪_Y)`
  obtain ⟨J, s, hJ, hs⟩ :=
    DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ (structureComplex i)
  have := hJ
  have := hs
  let C := ((DCAG.Duality.closedQuotient i).sheafHomExactSupport.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj J
  have e2 : (LocallySmall.derivedSheafHomExactSupport i).obj
      (DerivedPushforward.derivedStructureSheaf Y).obj ≅ DerivedCategory.Q.obj C :=
    (LocallySmall.derivedSheafHomExactSupport i).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app _ ≪≫
          ((DerivedCategory.quotientCompQhIso _).app (structureComplex i)).symm) ≪≫
      AnyModel.derivedSheafHomExactSupportObjIso (DCAG.Duality.closedQuotient i) s hJ hs
  -- its cohomology sheaves are those of `⋀^r 𝒩 [-r]`
  obtain ⟨e3⟩ := nonempty_iso_normalExteriorComplex_of_homology i hi C
    (nonempty_homology_iso_normalExteriorTerm i hi s)
  exact ⟨e3.symm ≪≫ e2.symm ≪≫ e1.symm⟩

end DCAG.Duality.KoszulRegular
