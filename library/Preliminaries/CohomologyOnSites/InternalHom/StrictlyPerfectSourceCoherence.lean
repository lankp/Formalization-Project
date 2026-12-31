/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/StrictlyPerfectSourceCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.InternalHom.UnitSourceULift
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernelsOfSize
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Topologies.CoherentExtensionOnSite
public import Preliminaries.ModulesOnSites.Topologies.CoherentSectionUniverseLift
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SetTheory.FlatSurjective
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.KernelPairCoequalizer
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeReflectsRepresentable
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.SitesAndSheaves.Point.OfPrecoverage
public import Preliminaries.SitesAndSheaves.Topos.SpecialCocontinuousOfPrecoverage
import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherence of the cohomology of the internal Hom out of a strictly perfect complex

Let `X` be a ringed site, let `P` be a strictly perfect complex of `O`-modules and let `L` be a
complex of `O`-modules with coherent cohomology sheaves. Then the cohomology sheaves of
`SheafHom(P, L)` are coherent.

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_of_exact₅`,
  `DCAG.SheafOfModules.isWeakSerre_isCoherentOnSite`: the coherent modules on a site are a weak
  Serre subcategory.
* `AlgebraicGeometry.RingedSite.isCoherentOnSite_homology_sheafHomComplex_of_isStrictlyPerfect`: the
  cohomology of `SheafHom(P, L)` is coherent.
* `AlgebraicGeometry.RingedSite.isCoherentOnSite_homology_sheafHomComplex_of_approximation`: the
  cohomology of `SheafHom(A, J)` is coherent in low degrees for a complex `A` with a strictly
  perfect approximation and a bounded below K-injective complex `J` with coherent cohomology.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ZeroObject
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe m u v w c

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasSheafify J AddCommGrpCat.{m}]

/-- In an exact sequence `A₀ ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ A₄` of modules on a site with `A₀`, `A₁`, `A₃`, `A₄`
coherent, the module `A₂` is coherent. -/
theorem isCoherentOnSite_of_exact₅ {A₀ A₁ A₂ A₃ A₄ : SheafOfModules.{m} R}
    {f₀ : A₀ ⟶ A₁} {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄}
    (w₀ : f₀ ≫ f₁ = 0) (w₁ : f₁ ≫ f₂ = 0) (w₂ : f₂ ≫ f₃ = 0)
    (e₀ : (ShortComplex.mk f₀ f₁ w₀).Exact) (e₁ : (ShortComplex.mk f₁ f₂ w₁).Exact)
    (e₂ : (ShortComplex.mk f₂ f₃ w₂).Exact)
    (h₀ : _root_.SheafOfModules.IsCoherentOnSite A₀)
    (h₁ : _root_.SheafOfModules.IsCoherentOnSite A₁)
    (h₃ : _root_.SheafOfModules.IsCoherentOnSite A₃)
    (h₄ : _root_.SheafOfModules.IsCoherentOnSite A₄) :
    _root_.SheafOfModules.IsCoherentOnSite A₂ := by
  have hmono : Mono (cokernel.desc _ _ w₀) := e₀.mono_cokernelDesc
  have hepi : Epi (kernel.lift _ _ w₂) := e₂.epi_kernelLift
  have wM : cokernel.desc _ _ w₀ ≫ f₂ = 0 := by
    rw [← cancel_epi (cokernel.π f₀), cokernel.π_desc_assoc, comp_zero, w₁]
  have hM : (ShortComplex.mk (cokernel.desc _ _ w₀) f₂ wM).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk f₁ f₂ w₁)
      (S₂ := ShortComplex.mk (cokernel.desc _ _ w₀) f₂ wM)
      ⟨cokernel.π _, 𝟙 _, 𝟙 _, by simp, by simp⟩).1 e₁
  have hz : cokernel.desc _ _ w₀ ≫ kernel.lift _ _ w₂ = 0 := by
    rw [← cancel_mono (kernel.ι f₃)]
    simp [wM]
  have hSE : (ShortComplex.mk _ _ hz).ShortExact :=
    ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono
        (S₁ := ShortComplex.mk (cokernel.desc _ _ w₀) (kernel.lift _ _ w₂) hz)
        (S₂ := ShortComplex.mk (cokernel.desc _ _ w₀) f₂ wM)
        ⟨𝟙 _, 𝟙 _, kernel.ι _, by simp, by simp⟩).2 hM) hmono hepi
  exact isCoherentOnSite_X₂_of_shortExact hSE (isCoherentOnSite_cokernel' f₀ h₀ h₁)
    (isCoherentOnSite_kernel h₃ h₄ f₃)

/-- The coherent modules on a site are a weak Serre subcategory. -/
@[sga "6 IV 2.4" "more general"]
theorem isWeakSerre_isCoherentOnSite :
    WeakSerre.IsWeakSerre
      (fun M : SheafOfModules.{m} R ↦ _root_.SheafOfModules.IsCoherentOnSite M) where
  isClosedUnderIsomorphisms := ⟨fun e h ↦ isCoherentOnSite_of_iso e h⟩
  nonempty := ⟨0, isCoherentOnSite_zero (isZero_zero _)⟩
  mem_of_exact5 E h₀ h₁ h₃ h₄ :=
    isCoherentOnSite_of_exact₅ E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

/-- A retract of a coherent module on a site is coherent. -/
theorem isCoherentOnSite_of_retract {M N : SheafOfModules.{m} R} (h : Retract M N)
    (hN : _root_.SheafOfModules.IsCoherentOnSite N) :
    _root_.SheafOfModules.IsCoherentOnSite M :=
  DerivedCategoryB.retract_mem_of_isWeakSerre _ isWeakSerre_isCoherentOnSite h hN

end DCAG.SheafOfModules

namespace AlgebraicGeometry.RingedSite

section StrictlyPerfect

variable (X : RingedSite.{u, v, w}) [HasSheafify X.J AddCommGrpCat.{max u v w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  (L : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ)

/-- Let `S` split in each degree. If the cohomology of `SheafHom(S.X₁, L)` and of
`SheafHom(S.X₃, L)` is coherent, then so is that of `SheafHom(S.X₂, L)`. -/
private lemma isCoherentOnSite_homology_of_degreewiseSplit
    (S : ShortComplex (CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval _ _ p)).Splitting)
    (h₁ : ∀ j, SheafOfModules.IsCoherentOnSite ((sheafHomComplex X S.X₁ L).obj.homology j))
    (h₃ : ∀ j, SheafOfModules.IsCoherentOnSite ((sheafHomComplex X S.X₃ L).obj.homology j))
    (j : ℤ) : SheafOfModules.IsCoherentOnSite ((sheafHomComplex X S.X₂ L).obj.homology j) := by
  have hT := internalHomShortComplex_shortExact X S L σ
  exact DCAG.SheafOfModules.isCoherentOnSite_of_exact₅ _ _ _
    (hT.homology_exact₁ (j - 1) j (by simp)) (hT.homology_exact₂ j)
    (hT.homology_exact₃ j (j + 1) (by simp)) (h₁ (j - 1)) (h₃ j) (h₁ j) (h₃ (j + 1))

/-- If the cohomology of `L` is coherent, then so is that of `SheafHom(O[-k], L)`. -/
private lemma isCoherentOnSite_homology_of_unit
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (hL : ∀ q, SheafOfModules.IsCoherentOnSite (L.homology q)) (k j : ℤ) :
    SheafOfModules.IsCoherentOnSite ((sheafHomComplex X ((HomologicalComplex.single _ (.up ℤ) k).obj
      (SheafOfModules.unit (ringSheaf X.O))) L).obj.homology j) := by
  let E := (HomologicalComplex.single _ (ComplexShape.up ℤ) k).obj
    (SheafOfModules.unit (ringSheaf X.O))
  let G := SheafOfModules.uliftForPresentationFunctor.{u, v, w, w, max u v w}
    (R := ringSheaf X.O)
  have : PreservesFiniteLimits G :=
    SheafOfModules.preservesFiniteLimits_uliftForPresentationFunctor (ringSheaf X.O)
  have : PreservesFiniteColimits G :=
    SheafOfModules.preservesFiniteColimits_uliftForPresentationFunctor.{u, v, w, w, max u v w}
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  let e₁ := (sheafHomComplex X E L).obj.homologyIsoSc' (j - 1) j (j + 1) (by simp) (by simp)
  let e₂ := ShortComplex.homologyMapIso (homUnitShortComplexULiftIso X (F := L) k (j - 1) j (j + 1)
    (by lia) rfl (HomologicalComplex.singleObjXSelf _ k _)
    (HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) k _ k (k + 1))
    (HomologicalComplex.isZero_single_obj_X _ k _))
  let e₃ := (L.sc' (k + (j - 1)) (k + j) (k + (j + 1))).mapHomologyIso G
  let e₄ := G.mapIso (L.homologyIsoSc' (k + (j - 1)) (k + j) (k + (j + 1))
    (by simp; lia) (by simp; lia)).symm
  exact DCAG.SheafOfModules.isCoherentOnSite_of_iso (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄).symm
    (SheafOfModules.isCoherentOnSite_uliftForPresentation _ (hL (k + j)))

/-- If the cohomology of `SheafHom(E', L)` is coherent, then so is that of `SheafHom(E, L)` for
every retract `E` of `E'`. -/
private lemma isCoherentOnSite_homology_of_retract
    {E E' : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (ρ : Retract E E')
    (h : ∀ j, SheafOfModules.IsCoherentOnSite ((sheafHomComplex X E' L).obj.homology j)) (j : ℤ) :
    SheafOfModules.IsCoherentOnSite ((sheafHomComplex X E L).obj.homology j) :=
  DCAG.SheafOfModules.isCoherentOnSite_of_retract
    ((⟨homMap X ρ.r (𝟙 L), homMap X ρ.i (𝟙 L), by
      rw [homMap_comp, ρ.retract, Category.comp_id, homMap_id]⟩ :
      Retract (sheafHomComplex X E L).obj (sheafHomComplex X E' L).obj).map
        (HomologicalComplex.homologyFunctor _ _ j)) (h j)

attribute [local instance] Abelian.hasFiniteBiproducts in
omit [HasSheafify X.J AddCommGrpCat.{max u v w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}] in
/-- A direct summand of a finite free module is a direct summand of a biproduct `Oⁿ`. -/
private lemma exists_retract_biproduct_unit
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {Q : SheafOfModules.{w} (ringSheaf X.O)}
    (hQ : _root_.IsDirectSummandOfFiniteFree (ringSheaf X.O) Q) :
    ∃ n : ℕ, Nonempty (Retract Q (⨁ fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf X.O))) := by
  obtain ⟨n, i, r, hir⟩ := (_root_.isDirectSummandOfFiniteFree_iff_free (ringSheaf X.O) Q).1 hQ
  let e : SheafOfModules.free (R := ringSheaf X.O) (ULift.{w} (Fin n)) ≅
      ⨁ fun _ : Fin n ↦ SheafOfModules.unit (ringSheaf X.O) :=
    (SheafOfModules.isColimitFreeCofan (ULift.{w} (Fin n))).coconePointUniqueUpToIso
      (biproduct.isColimit fun _ ↦ SheafOfModules.unit (ringSheaf X.O)) ≪≫
        biproduct.whiskerEquiv (f := fun _ ↦ SheafOfModules.unit (ringSheaf X.O))
          (g := fun _ ↦ SheafOfModules.unit (ringSheaf X.O)) Equiv.ulift fun _ ↦ Iso.refl _
  exact ⟨n, ⟨(⟨i, r, hir⟩ : Retract Q _).trans e.retract⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- Let `P` be a strictly perfect complex and let `L` be a complex with coherent cohomology sheaves.
Then the cohomology sheaves of `SheafHom(P, L)` are coherent. -/
theorem isCoherentOnSite_homology_sheafHomComplex_of_isStrictlyPerfect
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (P : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ)
    (hP : _root_.IsStrictlyPerfect (ringSheaf X.O) P)
    (hL : ∀ q, SheafOfModules.IsCoherentOnSite (L.homology q)) (j : ℤ) :
    SheafOfModules.IsCoherentOnSite ((sheafHomComplex X P L).obj.homology j) := by
  let Q : ObjectProperty (CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) := fun E ↦
    ∀ j, SheafOfModules.IsCoherentOnSite ((sheafHomComplex X E L).obj.homology j)
  have : Q.IsStableUnderRetracts := ⟨isCoherentOnSite_homology_of_retract X L⟩
  exact CochainComplex.prop_of_bounded_of_retract Q
    (fun E hE j ↦ DCAG.SheafOfModules.isCoherentOnSite_zero
      ((HomologicalComplex.homologyFunctor _ _ j).map_isZero
        (sheafHomComplex_isZero_of_isZero X hE L)))
    (isCoherentOnSite_homology_of_degreewiseSplit X L) (SheafOfModules.unit (ringSheaf X.O))
    (isCoherentOnSite_homology_of_unit X L hL) P hP.bounded
    (fun i ↦ exists_retract_biproduct_unit X (hP.termDirectSummand i)) j

end StrictlyPerfect

variable (Y : RingedSite.{c, u, u}) [EssentiallySmall.{u} Y.C]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : Y.C, HasWeakSheafify (Y.J.over U) AddCommGrpCat.{u}]
  [∀ U : Y.C, (Y.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{max c u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{max c u}]

/-- If `C'` has no cohomology above degree `d` and `J'` is K-injective and zero below degree `b`,
then `Hⁿ(SheafHom(C', J')) = 0` for `n < b - d`. -/
theorem isZero_homology_sheafHomComplex_of_isLE
    (C' J' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (d b : ℤ)
    [C'.IsLE d] [J'.IsKInjective] [J'.IsStrictlyGE b] (n : ℤ) (hn : n < b - d) :
    IsZero ((sheafHomComplex Y C' J').obj.homology n) := by
  have hq : QuasiIso (homMap Y (C'.ιTruncLE d) (𝟙 J')) :=
    homMap_quasiIso Y (𝟙 J') (C'.ιTruncLE d)
  have := isStrictlyGE_sheafHomComplex Y (C'.truncLE d) J' d b
  have h0 : IsZero ((sheafHomComplex Y (C'.truncLE d) J').obj.homology n) :=
    ((sheafHomComplex Y (C'.truncLE d) J').obj.exactAt_of_isGE (b - d) n hn).isZero_homology
  exact IsZero.of_iso h0 (asIso (HomologicalComplex.homologyMap
    (homMap Y (C'.ιTruncLE d) (𝟙 J')) n))

/-- Let `α : P ⟶ A'` be a morphism of complexes whose cone has no cohomology in degrees `≥ m`, and
let `J'` be K-injective and zero below degree `b`. For `n + 1 ≤ b - m`, the isomorphism
`Hⁿ(SheafHom(A', J')) ≅ Hⁿ⁺¹(SheafHom(P⟦1⟧, J'))`. -/
def sheafHomComplexHomologyIsoOfApproximation
    {P A' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ} (α : P ⟶ A')
    (J' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (m b n : ℤ)
    (hcone : ∀ i, m ≤ i → IsZero ((CochainComplex.mappingCone α).homology i))
    [J'.IsKInjective] [J'.IsStrictlyGE b] (hn : n + 1 ≤ b - m) :
    (sheafHomComplex Y A' J').obj.homology n ≅
      (sheafHomComplex Y (P⟦(1 : ℤ)⟧) J').obj.homology (n + 1) := by
  have : (CochainComplex.mappingCone α).IsLE (m - 1) := (CochainComplex.isLE_iff _ _).2 fun i hi ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hcone i (by lia))
  exact (internalHomShortComplex_shortExact Y
    (CochainComplex.mappingCone.triangleRotateShortComplex α) J'
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting α)).δIso n (n + 1) (by simp)
    (isZero_homology_sheafHomComplex_of_isLE Y (CochainComplex.mappingCone α) J' (m - 1) b n
      (by lia))
    (isZero_homology_sheafHomComplex_of_isLE Y (CochainComplex.mappingCone α) J' (m - 1) b
      (n + 1) (by lia))

/-- Let `α : P ⟶ A'` be a morphism from a strictly perfect complex whose cone has no cohomology in
degrees `≥ m`, and let `J'` be a K-injective complex which is zero below degree `b` and has coherent
cohomology. Then `Hⁿ(SheafHom(A', J'))` is coherent for `n + 1 ≤ b - m`. -/
theorem isCoherentOnSite_homology_sheafHomComplex_of_approximation
    {P A' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (hP : _root_.IsStrictlyPerfect (ringSheaf Y.O) P) (α : P ⟶ A')
    (J' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (m b n : ℤ)
    (hcone : ∀ i, m ≤ i → IsZero ((CochainComplex.mappingCone α).homology i))
    [J'.IsKInjective] [J'.IsStrictlyGE b]
    (hJ : ∀ q, SheafOfModules.IsCoherentOnSite (J'.homology q)) (hn : n + 1 ≤ b - m) :
    SheafOfModules.IsCoherentOnSite ((sheafHomComplex Y A' J').obj.homology n) :=
  DCAG.SheafOfModules.isCoherentOnSite_of_iso
    (sheafHomComplexHomologyIsoOfApproximation Y α J' m b n hcone hn).symm
    (isCoherentOnSite_homology_sheafHomComplex_of_isStrictlyPerfect Y J' (P⟦(1 : ℤ)⟧)
      (SheafOfModules.isStrictlyPerfect_shift (ringSheaf Y.O) hP 1) hJ (n + 1))

end AlgebraicGeometry.RingedSite

end
