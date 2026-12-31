/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The associated module on the small étale site

Let `S` be a scheme of a big étale site. The inclusion of the opens of `S` into the small étale site
is a morphism of ringed sites from the small étale site to the small Zariski site. The associated
module `𝓕^a` of an `𝒪_S`-module `𝓕` is its pullback along this morphism.

## Main definitions

* `AlgebraicGeometry.SmallEtale.opensToSmallEtale`: the inclusion of the opens of `S` into the small
  étale site.
* `AlgebraicGeometry.SmallEtale.structureMap`: the comparison of the structure sheaves.
* `AlgebraicGeometry.SmallEtale.associatedModule`: the functor `𝓕 ↦ 𝓕^a`.
* `AlgebraicGeometry.SmallEtale.restrictModule`: the restriction of a module on the small étale site
  to the opens of `S`.
* `AlgebraicGeometry.SmallEtale.associatedModuleAdjunction`: the associated module is left adjoint
  to the restriction.

## Main results

* `AlgebraicGeometry.SmallEtale.presieve₀_mem_precoverage_of_etale`: a jointly surjective family of
  étale morphisms of the small étale site is a covering family.
* `AlgebraicGeometry.SmallEtale.isContinuous_opensToSmallEtale`: the inclusion of the opens is
  continuous.
* `AlgebraicGeometry.SmallEtale.isIso_pullbackObjUnitToUnit`: the associated module of `𝒪_S` is the
  structure sheaf.

## References

* [Stacks Project, Tag 03DC](https://stacks.math.columbia.edu/tag/03DC)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.BigEtaleOver

/-- An open subscheme of a scheme of a big étale site belongs to it. -/
theorem contains_opens (B : BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (U : S.Opens) : B.Contains (U : Scheme.{u}) :=
  Scheme.size_lt_of_isOpenImmersion U.ι hS

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open of `S` as an object of the big étale category over `S`, via its open immersion. -/
@[implicit_reducible]
def opensObj (U : S.Opens) : BigEtaleOver B S hS :=
  Over.mk (ObjectProperty.homMk
    (X := B.obj (U : Scheme.{u}) (contains_opens B hS U)) U.ι)

/-- The structure morphism of `opensObj`. -/
@[simp]
theorem opensObj_hom_hom (U : S.Opens) :
    (opensObj B S hS U).hom.hom = U.ι := rfl

/-- The inclusion of an open of `S` into a larger one, as a morphism of the big étale site over
`S`. -/
@[implicit_reducible]
noncomputable def opensHom {U V : S.Opens} (h : U ≤ V) :
    opensObj B S hS U ⟶ opensObj B S hS V :=
  Over.homMk (ObjectProperty.homMk
    (X := B.obj (U : Scheme.{u}) (contains_opens B hS U))
    (Y := B.obj (V : Scheme.{u}) (contains_opens B hS V)) (S.homOfLE h))
    (by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, opensObj_hom_hom, opensObj_hom_hom]
      exact S.homOfLE_ι h)

/-- The morphism of schemes underlying `opensHom`. -/
@[simp]
theorem opensHom_left_hom {U V : S.Opens} (h : U ≤ V) :
    (opensHom B S hS h).left.hom = S.homOfLE h := rfl

/-- Let `f : Z ⟶ U` be a morphism from an object of the big étale site over `S` to an open of
`S`. The structure morphism of `Z` is `f` followed by the inclusion of `U`. -/
theorem hom_hom_eq {Z : BigEtaleOver B S hS} {U : S.Opens}
    (f : Z ⟶ opensObj B S hS U) : Z.hom.hom = f.left.hom ≫ U.ι := by
  rw [← opensObj_hom_hom B S hS U, ← ObjectProperty.FullSubcategory.comp_hom]
  exact congrArg (fun k : Z.left ⟶ B.obj S hS ↦ k.hom) (Over.w f).symm

/-- If an object of the big étale site over `S` has a morphism to an open `U` of `S`, then its
image in `S` lies in `U`. -/
theorem range_le_of_hom {Z : BigEtaleOver B S hS} {U : S.Opens}
    (f : Z ⟶ opensObj B S hS U) : Set.range ⇑Z.hom.hom ⊆ (U : Set S) := by
  rw [← Scheme.Opens.range_ι U]
  rintro x ⟨y, rfl⟩
  exact ⟨f.left.hom y, by rw [hom_hom_eq B S hS f]; simp⟩

/-- A morphism to an open `U` of `S` from an object of the big étale site over `S` whose image lies
in `U`. -/
noncomputable def homOfRangeLe {Z : BigEtaleOver B S hS} (U : S.Opens)
    (h : Set.range ⇑Z.hom.hom ⊆ (U : Set S)) : Z ⟶ opensObj B S hS U :=
  Over.homMk (ObjectProperty.homMk
      (IsOpenImmersion.lift U.ι Z.hom.hom (by rwa [Scheme.Opens.range_ι])))
    (by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, opensObj_hom_hom]
      exact IsOpenImmersion.lift_fac U.ι Z.hom.hom _)

/-- There is at most one morphism from an object of the big étale site over `S` to an open of
`S`. -/
theorem subsingleton_hom_opensObj (Z : BigEtaleOver B S hS) (U : S.Opens) :
    Subsingleton (Z ⟶ opensObj B S hS U) := by
  refine ⟨fun f g ↦ ?_⟩
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  rw [← cancel_mono U.ι, ← hom_hom_eq B S hS f, ← hom_hom_eq B S hS g]

/-- The inclusion of the opens of `S` into the big étale site over `S`. -/
noncomputable def opensToBigEtale : S.Opens ⥤ BigEtaleOver B S hS where
  obj U := opensObj B S hS U
  map {_ _} h := opensHom B S hS (leOfHom h)
  map_id U := by
    apply Over.OverMorphism.ext; apply ObjectProperty.hom_ext
    rw [opensHom_left_hom, Over.id_left, ObjectProperty.FullSubcategory.id_hom,
      Scheme.homOfLE_rfl]
    rfl
  map_comp f g := by
    apply Over.OverMorphism.ext; apply ObjectProperty.hom_ext
    rw [opensHom_left_hom, Over.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      opensHom_left_hom, opensHom_left_hom, Scheme.homOfLE_homOfLE]

end AlgebraicGeometry.BigEtaleOver

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open of `S` is étale over `S`. -/
theorem isEtaleOver_opensObj (U : S.Opens) :
    BigEtaleOver.IsEtaleOver B S hS (BigEtaleOver.opensObj B S hS U) :=
  inferInstanceAs (Etale U.ι)

/-- An open of `S` as an object of the small étale site of `S`. -/
@[implicit_reducible]
def opensObj (U : S.Opens) : SmallEtale B S hS :=
  ⟨BigEtaleOver.opensObj B S hS U, isEtaleOver_opensObj B S hS U⟩

/-- The inclusion of the opens of `S` into the small étale site of `S`. -/
noncomputable def opensToSmallEtale : S.Opens ⥤ SmallEtale B S hS where
  obj U := opensObj B S hS U
  map {_ _} h := ObjectProperty.homMk (BigEtaleOver.opensHom B S hS (leOfHom h))
  map_id U := ObjectProperty.hom_ext _ ((BigEtaleOver.opensToBigEtale B S hS).map_id U)
  map_comp f g := ObjectProperty.hom_ext _ ((BigEtaleOver.opensToBigEtale B S hS).map_comp f g)

/-- The morphism of schemes underlying the image of an inclusion of opens in the small étale
site. -/
@[simp]
theorem opensToSmallEtale_map_hom_left_hom {U V : S.Opens} (h : U ⟶ V) :
    ((opensToSmallEtale B S hS).map h).hom.left.hom = S.homOfLE (leOfHom h) := rfl

/-! ### Coverings -/

/-- A jointly surjective family of étale morphisms of the small étale site of `S` is a covering
family. -/
theorem presieve₀_mem_precoverage_of_etale {X : SmallEtale B S hS}
    (E : PreZeroHypercover.{u + 1} X)
    (hsurj : ∀ x : ↥((toScheme B S hS).obj X),
      ∃ i, x ∈ Set.range ⇑((E.map (toScheme B S hS)).f i))
    (het : ∀ i, Etale ((E.map (toScheme B S hS)).f i)) :
    E.presieve₀ ∈ precoverage B S hS X := by
  have hsmall : precoverage B S hS
      = (BigEtaleOver.precoverage B S hS).comap (inclusion B S hS) :=
    smallEtale_precoverage_eq_comap B (B.obj S hS)
  have hbig : BigEtaleOver.precoverage B S hS
      = B.precoverage.comap (Over.forget (B.obj S hS)) :=
    bigEtaleOver_precoverage_eq_comap B S hS
  rw [hsmall, Precoverage.mem_comap_iff, hbig, Precoverage.mem_comap_iff,
    ← PreZeroHypercover.presieve₀_map, ← PreZeroHypercover.presieve₀_map,
    BigEtaleSite.mem_precoverage_iff]
  have hcov : IsEtaleCovering (κ := B.cutoff)
      ⟨_, (E.map (inclusion B S hS)).map (Over.forget (B.obj S hS))⟩ :=
    (Scheme.presieve₀_mem_precoverage_iff _).mpr
      ⟨fun x ↦ hsurj x, het⟩
  obtain ⟨W, hW, hcomb⟩ := B.exists_covering_rep _ hcov
  obtain ⟨W₀, F⟩ := W
  obtain ⟨hobj, hce⟩ := hcomb
  cases hobj
  dsimp only at hce
  exact ⟨F, PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hce, hW⟩

/-- A jointly surjective family of open immersions of the small étale site of `S` is a covering
family. -/
theorem presieve₀_mem_precoverage_of_isOpenImmersion {X : SmallEtale B S hS}
    (E : PreZeroHypercover.{u + 1} X)
    (hsurj : ∀ x : ↥((toScheme B S hS).obj X),
      ∃ i, x ∈ Set.range ⇑((E.map (toScheme B S hS)).f i))
    (himm : ∀ i, IsOpenImmersion ((E.map (toScheme B S hS)).f i)) :
    E.presieve₀ ∈ precoverage B S hS X :=
  presieve₀_mem_precoverage_of_etale B S hS E hsurj fun i ↦
    have := himm i
    inferInstance

/-- The family of morphisms of the small étale site given by the members of a sieve on an open of
`S`. -/
noncomputable def opensHypercover {U : S.Opens} (R : Sieve U) :
    PreZeroHypercover.{u + 1} (opensObj B S hS U) where
  I₀ := ULift.{u + 1} (Σ V : S.Opens, { h : V ⟶ U // R.arrows h })
  X i := opensObj B S hS i.down.1
  f i := (opensToSmallEtale B S hS).map i.down.2.1

/-- A covering sieve on an open of `S` gives a covering family of the small étale site. -/
theorem presieve₀_opensHypercover_mem_precoverage {U : S.Opens} (R : Sieve U)
    (hR : R ∈ Opens.grothendieckTopology ↥S U) :
    (opensHypercover B S hS R).presieve₀ ∈ precoverage B S hS (opensObj B S hS U) := by
  refine presieve₀_mem_precoverage_of_isOpenImmersion B S hS _ (fun x ↦ ?_)
    (fun i ↦ inferInstanceAs (IsOpenImmersion (S.homOfLE (leOfHom i.down.2.1))))
  obtain ⟨V, g, hg, hV⟩ := hR x.1 x.2
  refine ⟨⟨⟨V, g, hg⟩⟩, ⟨⟨x.1, hV⟩, ?_⟩⟩
  exact (Scheme.homOfLE_apply' (leOfHom g) x.1 hV).trans (Subtype.ext rfl)

/-- The inclusion of the opens of `S` into the small étale site preserves covering sieves. -/
theorem coverPreserving_opensToSmallEtale :
    CoverPreserving (Opens.grothendieckTopology ↥S) (topology B S hS)
      (opensToSmallEtale B S hS) := by
  refine ⟨fun {U R} hR ↦ ?_⟩
  refine (topology B S hS).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck
      (presieve₀_opensHypercover_mem_precoverage B S hS R hR))
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro Y g ⟨i⟩
  exact ⟨i.down.1, i.down.2.1, 𝟙 _, i.down.2.2, (Category.id_comp _).symm⟩

/-- A morphism to an open `U` of `S` from an object of the small étale site of `S` whose image lies
in `U`. -/
noncomputable def homOfRangeLe {Z : SmallEtale B S hS} (U : S.Opens)
    (h : Set.range ⇑Z.obj.hom.hom ⊆ (U : Set S)) : Z ⟶ opensObj B S hS U :=
  ObjectProperty.homMk (BigEtaleOver.homOfRangeLe B S hS U h)

/-- There is at most one morphism from an object of the small étale site of `S` to an open of
`S`. -/
instance subsingleton_hom_opensToSmallEtale (Z : SmallEtale B S hS) (U : S.Opens) :
    Subsingleton (Z ⟶ (opensToSmallEtale B S hS).obj U) :=
  ⟨fun f g ↦ ObjectProperty.hom_ext _
    ((BigEtaleOver.subsingleton_hom_opensObj B S hS Z.obj U).allEq f.hom g.hom)⟩

/-- The inclusion of the opens of `S` into the small étale site is representably flat. -/
instance representablyFlat_opensToSmallEtale :
    RepresentablyFlat (opensToSmallEtale B S hS) := by
  refine ⟨fun Z ↦ { cone_objs := ?_, cone_maps := ?_, nonempty := ?_ }⟩
  · intro A C
    have hA := BigEtaleOver.range_le_of_hom B S hS A.hom.hom
    have hC := BigEtaleOver.range_le_of_hom B S hS C.hom.hom
    exact ⟨StructuredArrow.mk (Y := A.right ⊓ C.right)
      (homOfRangeLe B S hS _ (Set.subset_inter hA hC)),
      StructuredArrow.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _),
      StructuredArrow.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _), trivial⟩
  · intro A C f g
    refine ⟨A, 𝟙 _, ?_⟩
    simp only [Category.id_comp]
    exact StructuredArrow.hom_ext f g (Subsingleton.elim _ _)
  · exact ⟨StructuredArrow.mk (Y := ⊤) (homOfRangeLe B S hS ⊤ (by simp))⟩

/-- The inclusion of the opens of `S` into the small étale site is a final functor. -/
instance final_opensToSmallEtale : (opensToSmallEtale B S hS).Final :=
  ⟨fun _ ↦ IsCofiltered.isConnected _⟩

/-- The inclusion of the opens of `S` into the small étale site is continuous. -/
instance isContinuous_opensToSmallEtale :
    (opensToSmallEtale B S hS).IsContinuous (Opens.grothendieckTopology ↥S)
      (topology B S hS) :=
  CategoryTheory.Functor.isContinuous_iff_coverPreserving.2
    (coverPreserving_opensToSmallEtale B S hS)

/-- Abelian presheaves on the small étale site of `S` have a sheafification. -/
instance hasWeakSheafify_smallEtale :
    HasWeakSheafify (topology B S hS) AddCommGrpCat.{u} := by
  have : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{u} _ _
  infer_instance

/-- The weak equivalences of abelian presheaves on the small étale site of `S` are the locally
bijective morphisms. -/
instance wEqualsLocallyBijective_smallEtale :
    (topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-! ### The associated module -/

/-- The comparison of the structure sheaves of the small Zariski site and the small étale site of
`S`. Over an open `U` it is the identification of `Γ(S, U)` with the functions on the open
subscheme `U`. -/
noncomputable def structureMap :
    S.ringCatSheaf ⟶ ((opensToSmallEtale B S hS).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology ↥S) (topology B S hS)).obj (structureSheaf B S hS) where
  hom :=
    { app := fun U ↦ (CategoryTheory.forget₂ CommRingCat RingCat.{u}).map
        (Scheme.Opens.topIso U.unop).inv
      naturality := fun U V h ↦ by
        dsimp
        exact (((CategoryTheory.forget₂ CommRingCat RingCat.{u}).map_comp _ _).symm.trans
          ((congrArg _ (Scheme.Opens.topIso_inv_appTop (X := S) (leOfHom h.unop)).symm).trans
            ((CategoryTheory.forget₂ CommRingCat RingCat.{u}).map_comp _ _))) }

/-- The comparison `structureMap` over an open of `S`. -/
@[simp]
theorem structureMap_hom_app (U : (S.Opens)ᵒᵖ) :
    (structureMap B S hS).hom.app U
      = (CategoryTheory.forget₂ CommRingCat RingCat.{u}).map
          (Scheme.Opens.topIso U.unop).inv := rfl

/-- The pushforward of presheaves of modules from the small étale site to the small Zariski site
has a left adjoint. -/
instance presheafPushforward_isRightAdjoint :
    (PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).IsRightAdjoint :=
  DCAG.ModulePullback.isRightAdjoint_pushforward _

/-- The pushforward of sheaves of modules from the small étale site to the small Zariski site has
a left adjoint. -/
instance sheafPushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (structureMap B S hS)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction.{u} (structureMap B S hS)).isRightAdjoint

/-- The associated module functor `𝓕 ↦ 𝓕^a` of the small étale site of `S`: the pullback of
`𝒪_S`-modules along the morphism of ringed sites to the small Zariski site. -/
@[stacks 03DU "(4), small étale site"]
noncomputable def associatedModule :
    S.Modules ⥤ SheafOfModules.{u} (structureSheaf B S hS) :=
  SheafOfModules.pullback.{u} (structureMap B S hS)

/-- The restriction of sheaves of modules on the small étale site to the opens of `S`. -/
noncomputable def restrictModule :
    SheafOfModules.{u} (structureSheaf B S hS) ⥤ S.Modules :=
  SheafOfModules.pushforward.{u} (structureMap B S hS)

/-- The associated module functor of the small étale site is left adjoint to the restriction to
the opens of `S`. -/
noncomputable def associatedModuleAdjunction :
    associatedModule B S hS ⊣ restrictModule B S hS :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS)

/-- The associated module functor of the small étale site is a left adjoint. -/
instance isLeftAdjoint_associatedModule :
    (associatedModule B S hS).IsLeftAdjoint :=
  (associatedModuleAdjunction B S hS).isLeftAdjoint

/-- The associated module functor of the small étale site preserves colimits. -/
noncomputable instance preservesColimitsOfSize_associatedModule.{w, w'} :
    PreservesColimitsOfSize.{w, w'} (associatedModule B S hS) :=
  (associatedModuleAdjunction B S hS).leftAdjoint_preservesColimits

/-- The associated module of `𝒪_S` on the small étale site is the structure sheaf. -/
instance isIso_pullbackObjUnitToUnit :
    IsIso (SheafOfModules.pullbackObjUnitToUnit.{u} (structureMap B S hS)) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

end AlgebraicGeometry.SmallEtale

end
