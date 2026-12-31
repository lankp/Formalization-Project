/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/SupportedDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TildeFactorization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictUnit
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Dévissage of complexes with support in a closed subset

Let `X` be a quasi-compact scheme and `E` an object of `D(𝒪_X)` with cohomology supported on a
closed subset. For a covering by finitely many affine opens, each step of the induction removes one
of them from the support. So a property of objects holds for all `E` if it holds for zero objects,
satisfies a two-out-of-three condition, and can be reached by one step.

## Main results

* `DCAG.DerivedQCoh.exists_cocone_supportedOn_inter_compl`
* `DCAG.DerivedQCoh.property_of_finite_affine_support`

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
-/

-- The locally small derived categories of sheaves of modules.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated TopologicalSpace ExtensionByZeroModules ZeroObject

universe u

namespace DCAG.DerivedQCoh

/-! ### Elementary properties of cohomological support -/

/-- If the cohomology of `E` is supported on `S` and `S ⊆ T`, then it is supported on `T`. -/
theorem cohomologySupportedOn_mono {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {S T : Set X} (hST : S ⊆ T)
    {E : DerivedCategory (SheafOfModules.{u} O)} (hE : CohomologySupportedOn O S E) :
    CohomologySupportedOn O T E := fun i x hx ↦ hE i x fun h ↦ hx (hST h)

/-- An object with cohomology supported on the empty set is zero. -/
theorem isZero_of_cohomologySupportedOn_empty {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (E : DerivedCategory (SheafOfModules.{u} O))
    (hE : CohomologySupportedOn O (∅ : Set X) E) : IsZero E := by
  apply DCAG.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj
  intro n
  apply SheafOfModules.isZero_of_isZero_stalk O
  intro x
  exact hE n x (by simp)

/-- If the restriction of `E` to an open `U` is zero, then the cohomology of `E` is supported on the
complement of `U`. -/
theorem cohomologySupportedOn_compl_of_isZero_restrict {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    (E : DerivedCategory (SheafOfModules.{u} O))
    [(jStar U O).Additive] [PreservesFiniteLimits (jStar U O)]
    [PreservesFiniteColimits (jStar U O)]
    (hE : IsZero ((jStar U O).mapDerivedCategory.obj E)) :
    CohomologySupportedOn O (Uᶜ : Set X) E := by
  intro i x hx
  let M : SheafOfModules.{u} O :=
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} O) i).obj E
  have hHi : IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (resRing U O)) i).obj
      ((jStar U O).mapDerivedCategory.obj E)) :=
    Functor.map_isZero (DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (resRing U O)) i) hE
  have hRestrict : IsZero ((jStar U O).obj M) :=
    hHi.of_iso ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (jStar U O) i).app E).symm
  let xU : U := ⟨x, by simpa using hx⟩
  have hS : IsZero ((SheafOfModules.toSheaf (resRing U O)).obj ((jStar U O).obj M)) :=
    Functor.map_isZero (SheafOfModules.toSheaf (resRing U O)) hRestrict
  have hStalk := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero
    ((SheafOfModules.toSheaf (resRing U O)).obj ((jStar U O).obj M))).mp hS xU
  exact hStalk.of_iso (TopCat.Presheaf.stalkRestrictIso U M.val.presheaf xU).symm

/-- If the cohomology of `E` is supported on `T` and the restriction of `E` to an open `U` is zero,
then the cohomology of `E` is supported on `T ∩ Uᶜ`. -/
theorem cohomologySupportedOn_inter_compl_of_isZero_restrict {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X) (U : Opens X)
    (E : DerivedCategory (SheafOfModules.{u} O)) (hT : CohomologySupportedOn O T E)
    [(jStar U O).Additive] [PreservesFiniteLimits (jStar U O)]
    [PreservesFiniteColimits (jStar U O)]
    (hU : IsZero ((jStar U O).mapDerivedCategory.obj E)) :
    CohomologySupportedOn O (T ∩ (Uᶜ : Set X)) E := by
  have hC := cohomologySupportedOn_compl_of_isZero_restrict O U E hU
  intro i x hx
  by_cases hxT : x ∈ T
  · exact hC i x fun h ↦ hx ⟨hxT, h⟩
  · exact hT i x hxT

/-- Let `f : E ⟶ F` be a morphism of objects with cohomology supported on a closed set `T` that is
an isomorphism on an open `U`. Then `f` has a cone with cohomology supported on `T ∩ Uᶜ`. -/
theorem exists_cocone_supportedOn_inter_compl {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X) (hT : IsClosed T)
    (U : Opens X)
    (R : SheafOfModules.{u} O ⥤ SheafOfModules.{u} (resRing U O)) (hR : R = jStar U O)
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {E F : DerivedCategory (SheafOfModules.{u} O)} (f : E ⟶ F)
    (hE : CohomologySupportedOn O T E) (hF : CohomologySupportedOn O T F)
    (hIso : IsIso (R.mapDerivedCategory.map f)) :
    ∃ (G : DerivedCategory (SheafOfModules.{u} O)) (g : F ⟶ G) (δ : G ⟶ E⟦(1 : ℤ)⟧),
      (Triangle.mk f g δ ∈ distTriang _) ∧
        CohomologySupportedOn O (T ∩ (Uᶜ : Set X)) G := by
  subst hR
  let V : Opens X := ⟨Tᶜ, hT.isOpen_compl⟩
  obtain ⟨G, g, δ, hDist⟩ := distinguished_cocone_triangle f
  have hEV : IsZero ((jStar V O).mapDerivedCategory.obj E) :=
    AlgebraicGeometry.CohomologySupportedOn.isZero_mapDerivedCategory_jStar_obj hT hE
  have hFV : IsZero ((jStar V O).mapDerivedCategory.obj F) :=
    AlgebraicGeometry.CohomologySupportedOn.isZero_mapDerivedCategory_jStar_obj hT hF
  let Rv := (jStar V O).mapDerivedCategory
  let Ru := (jStar U O).mapDerivedCategory
  have hGV : IsZero (Rv.obj G) :=
    Triangle.isZero₃_of_isZero₁₂ (Rv.mapTriangle.obj (Triangle.mk f g δ))
      (Rv.map_distinguished _ hDist) hEV hFV
  have hGU : IsZero (Ru.obj G) :=
    Triangle.isZero₃_of_isIso₁ (Ru.mapTriangle.obj (Triangle.mk f g δ))
      (Ru.map_distinguished _ hDist) hIso
  have hGT : CohomologySupportedOn O T G := by
    have h := cohomologySupportedOn_compl_of_isZero_restrict O V G hGV
    intro i x hx
    exact h i x (by simpa [V] using hx)
  exact ⟨G, g, δ, hDist,
    cohomologySupportedOn_inter_compl_of_isZero_restrict O T U G hGT hGU⟩

/-! ### Restriction to an open subscheme -/

/-- If the cohomology of `E` is supported on `T`, then that of its restriction to an open `U` is
supported on `T ∩ U`. -/
theorem cohomologySupportedOn_derivedRestriction {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) (T : Set X)
    (R : SheafOfModules.{u} O ⥤ SheafOfModules.{u} (resRing U O)) (hR : R = jStar U O)
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (E : DerivedCategory (SheafOfModules.{u} O)) (hE : CohomologySupportedOn O T E) :
    CohomologySupportedOn (resRing U O) (Subtype.val ⁻¹' T)
      (R.mapDerivedCategory.obj E) := by
  subst hR
  intro n x hx
  exact (hE n x.1 hx).of_iso
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((toAb (resRing U O)).mapIso
        ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
          (jStar U O) n).app E))) ≪≫
      TopCat.Presheaf.stalkRestrictIso U
        (((DerivedCategory.homologyFunctor _ n).obj E).val.presheaf) x)

/-- Restriction to an open subscheme preserves quasi-coherent cohomology. -/
theorem isQuasicoherent_derivedRestriction (X : Scheme.{u}) (U : X.Opens)
    (R : SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (resRing U X.ringCatSheaf))
    (hR : R = jStar U X.ringCatSheaf)
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB
        (A := SheafOfModules.{u} U.toScheme.ringCatSheaf)
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)
      (R.mapDerivedCategory.obj E) := by
  subst hR
  intro n
  let M : X.Modules :=
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).obj E
  have : M.IsQuasicoherent := hE n
  have hM : ((jStar U X.ringCatSheaf).obj M).IsQuasicoherent := by
    rw [DCAG.Duality.OpenImmersion.jStar_eq_restrictFunctor X U]
    exact Scheme.Modules.isQuasicoherent_restrictFunctor U.ι M
  exact (SheafOfModules.isQuasicoherent.{u} U.toScheme.ringCatSheaf).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (jStar U X.ringCatSheaf) n).app E).symm hM

/-- An object of `D(QCoh(𝒪_X))` is zero if its image in `D(𝒪_X)` is. -/
theorem isZero_quasicoherent_of_isZero_derivedInclusion (X : Scheme.{u})
    (A : DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
    (hA : IsZero (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι).mapDerivedCategory.obj A)) :
    IsZero A := by
  let I := (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
  apply DCAG.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj
  intro n
  have hz : IsZero (I.obj ((DerivedCategory.homologyFunctor _ n).obj A)) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) n) hA).of_iso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso I n).app A).symm
  apply (IsZero.iff_id_eq_zero _).2
  apply I.map_injective
  simpa using (IsZero.iff_id_eq_zero _).1 hz

/-! ### The finite affine-cover induction -/

/-- A quasi-compact scheme has a finite covering by affine opens. -/
theorem exists_finite_affine_open_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ := by
  obtain ⟨ι, _, U, hU, h⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_finite_affineOpen_cover X
  exact ⟨ι, Fintype.ofFinite ι, U, hU, by ext x; simpa using h x⟩

/-- Let `X` be a quasi-compact scheme and `P`, `Q` properties of objects of `D(𝒪_X)` such that: `P`
holds for zero objects; if `P` holds for the second and third objects of a distinguished triangle,
then also for the first; and for every affine open `U`, every closed `S` and every `E` with `Q`,
supported on `S`, there is a distinguished triangle `E ⟶ E' ⟶ E'' ⟶ E⟦1⟧` where `E'` has `P` and
`E''` has `Q` and is supported on `S \ U`. Then every object with `Q` has `P`. -/
theorem property_of_finite_affine_support (X : Scheme.{u}) [CompactSpace X]
    (P Q : ObjectProperty (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)))
    (hzero : ∀ E, IsZero E → P E)
    (htri : ∀ (T : Triangle (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))),
      T ∈ distTriang _ → P T.obj₂ → P T.obj₃ → P T.obj₁)
    (hstep : ∀ (U : X.Opens), IsAffineOpen U → ∀ (S : Set X), IsClosed S → ∀ E, Q E →
      CohomologySupportedOn X.ringCatSheaf S E →
        ∃ (T : Triangle (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))),
          T.obj₁ = E ∧ T ∈ distTriang _ ∧ P T.obj₂ ∧ Q T.obj₃ ∧
            CohomologySupportedOn X.ringCatSheaf (S \ U) T.obj₃) :
    ∀ E, Q E → P E := by
  classical
  have hs : ∀ (s : Finset X.Opens), (∀ U ∈ s, IsAffineOpen U) →
      ∀ (S : Set X), IsClosed S → S ⊆ ⋃ U ∈ s, (U : Set X) →
        ∀ E, Q E → CohomologySupportedOn X.ringCatSheaf S E → P E := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ S _ hSE E _ hE
        have hS0 : S ⊆ ∅ := by simpa using hSE
        exact hzero E (isZero_of_cohomologySupportedOn_empty X.ringCatSheaf E
          (cohomologySupportedOn_mono X.ringCatSheaf hS0 hE))
    | @insert U s _ ih =>
        intro ha S hS hSE E hQE hE
        obtain ⟨T, hTE, hT, hP, hQ, hSupp⟩ := hstep U (ha U (by simp)) S hS E hQE hE
        have hrem : S \ (U : Set X) ⊆ ⋃ V ∈ s, (V : Set X) := by
          intro x hx
          obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hSE hx.1)
          rcases Finset.mem_insert.mp hV with rfl | hV
          · exact (hx.2 hxV).elim
          · exact Set.mem_iUnion₂.mpr ⟨V, hV, hxV⟩
        have hP3 := ih (fun V hV ↦ ha V (Finset.mem_insert_of_mem hV)) (S \ (U : Set X))
          (hS.inter U.isOpen.isClosed_compl) hrem T.obj₃ hQ hSupp
        exact hTE ▸ htri T hT hP hP3
  obtain ⟨ι, _, U, hU, hcover⟩ := exists_finite_affine_open_cover X
  refine fun E hE ↦ hs (Finset.univ.image U) (fun V hV ↦ ?_) Set.univ isClosed_univ (fun x _ ↦ ?_) E
    hE fun n x hx ↦ (hx (Set.mem_univ x)).elim
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    exact hU i
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover ▸ Opens.mem_top x)
    exact Set.mem_iUnion₂.mpr ⟨U i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩, hi⟩

end DCAG.DerivedQCoh

end
