/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleLocalBijectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSectionsComparison
public import SchemeTheory.Descent.Descent.SmallEtaleAssociatedModuleColimits

/-!
# The associated module on the small étale site is given by sections of pullbacks

Let `S` be a scheme of a big étale site and `𝓕` a quasi-coherent `𝒪_S`-module. The comparison
morphism from the pullback of `𝓕` as a presheaf of modules to `(f : T ⟶ S) ↦ Γ(T, f^*𝓕)` is locally
bijective for the small étale topology. Hence the functor `𝓕 ↦ 𝓕^a` is fully faithful on
quasi-coherent modules.

## Main definitions

* `AlgebraicGeometry.SmallEtale.openSubObj`: an open of an object of the small étale site, as an
  object of the site.
* `AlgebraicGeometry.SmallEtale.affineSubordinateCover`: the covering of an object by its affine
  opens over affine opens of `S`.

## Main results

* `AlgebraicGeometry.SmallEtale.isLocallySurjective_sectionsComparison` and
  `AlgebraicGeometry.SmallEtale.isLocallyInjective_sectionsComparison`: the comparison morphism is
  locally bijective.
* `AlgebraicGeometry.SmallEtale.isIso_sheafification_map_sectionsComparison`: the sheafification of
  the comparison morphism is an isomorphism.
* `AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent`: the unit `𝓕 ⟶ (𝓕^a)|_{S_Zar}` is an
  isomorphism at a quasi-coherent module.
* `AlgebraicGeometry.SmallEtale.fullyFaithfulAssociatedModuleQcoh'`: the functor `𝓕 ↦ 𝓕^a` is fully
  faithful on quasi-coherent modules.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open of the underlying scheme of an object of the small étale site of `S`, as an object of
the site. -/
@[implicit_reducible]
def openSubObj (T : SmallEtale B S hS) (V : T.obj.left.obj.Opens) : SmallEtale B S hS :=
  ⟨Over.mk (ObjectProperty.homMk
      (X := B.obj (V : Scheme.{u}) (BigEtaleOver.contains_opens B T.obj.left.property V))
      (Y := B.obj S hS) (V.ι ≫ T.obj.hom.hom)),
    (by
      have : Etale T.obj.hom.hom := T.property
      exact inferInstanceAs (Etale (V.ι ≫ T.obj.hom.hom)))⟩

/-- The structure morphism of `openSubObj`. -/
@[simp]
theorem openSubObj_hom_hom (T : SmallEtale B S hS) (V : T.obj.left.obj.Opens) :
    (openSubObj B S hS T V).obj.hom.hom = V.ι ≫ T.obj.hom.hom := rfl

/-- The open immersion of an open of an object of the small étale site, as a morphism of the
site. -/
@[implicit_reducible]
noncomputable def openSubHom (T : SmallEtale B S hS) (V : T.obj.left.obj.Opens) :
    openSubObj B S hS T V ⟶ T :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk
    (X := B.obj (V : Scheme.{u}) (BigEtaleOver.contains_opens B T.obj.left.property V)) V.ι)
    (ObjectProperty.hom_ext _ rfl))

/-- The morphism of schemes underlying `openSubHom`. -/
@[simp]
theorem openSubHom_hom_left_hom (T : SmallEtale B S hS) (V : T.obj.left.obj.Opens) :
    (openSubHom B S hS T V).hom.left.hom = V.ι := rfl

/-- The covering of an object `T` of the small étale site by the affine opens of `T` over an
affine open of `S`. -/
noncomputable def affineSubordinateCover (T : SmallEtale B S hS) :
    PreZeroHypercover.{u + 1} T where
  I₀ := ULift.{u + 1} (Σ V : T.obj.left.obj.affineOpens,
    {U : S.affineOpens // V.1 ≤ T.obj.hom.hom ⁻¹ᵁ U.1})
  X i := openSubObj B S hS T i.down.1.1
  f i := openSubHom B S hS T i.down.1.1

/-- The affine opens of an object of the small étale site over affine opens of `S` cover it. -/
theorem mem_topology_sieve₀_affineSubordinateCover (T : SmallEtale B S hS) :
    (affineSubordinateCover B S hS T).sieve₀ ∈ topology B S hS T := by
  refine Precoverage.generate_mem_toGrothendieck
    (presieve₀_mem_precoverage_of_isOpenImmersion B S hS _ (fun x ↦ ?_)
      (fun i ↦ inferInstanceAs (IsOpenImmersion (i.down.1.1.ι))))
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := S) (x := T.obj.hom.hom.base x) (U := (⊤ : S.Opens)) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (X := T.obj.left.obj) (x := x) (U := T.obj.hom.hom ⁻¹ᵁ U) hxU
  exact ⟨⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩⟩, ⟨⟨x, hxV⟩, rfl⟩⟩

/-- The comparison morphism at an open `U` of `S` sends the image of a section `a` of `F` over
`U` under the unit to the pullback of `a` to the open subscheme `U`. -/
theorem sectionsComparison_unit_app (F : S.Modules) (U : S.Opens)
    (a : ((SheafOfModules.forget S.ringCatSheaf).obj F).obj (op U)) :
    (sectionsComparison B S hS F).app (op ((opensToSmallEtale B S hS).obj U))
        (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
            (structureMap B S hS).hom).unit.app
          ((SheafOfModules.forget S.ringCatSheaf).obj F)).app (op U) a) =
      pullbackSectionHom U.ι F U ⊤ (Scheme.Opens.top_le_ι_preimage le_rfl) a := by
  have h := unit_comp_map_sectionsComparison B S hS F
  have h2 := congrArg (fun k : (SheafOfModules.forget S.ringCatSheaf).obj F ⟶
      (PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).obj
        (sectionsPresheafOfModules B S hS F) ↦ PresheafOfModules.Hom.app k (op U)) h
  rw [PresheafOfModules.comp_app] at h2
  exact ConcreteCategory.congr_hom h2 a

/-- Let `T` be an object of the small étale site over an open `U` of `S`. The comparison morphism
at `T` sends the image of a section `a` of `F` over `U` to the pullback of `a` to `T`. -/
theorem sectionsComparison_app_map_unit (F : S.Modules)
    {T : SmallEtale B S hS} {U : S.Opens} (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (hX : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ T.obj.hom.hom ⁻¹ᵁ U)
    (a : ((SheafOfModules.forget S.ringCatSheaf).obj F).obj (op U)) :
    ModuleCat.Hom.hom ((sectionsComparison B S hS F).app (op T))
        (((PresheafOfModules.pullback.{u} (structureMap B S hS).hom).obj
          ((SheafOfModules.forget S.ringCatSheaf).obj F)).map j.op
            (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
              (structureMap B S hS).hom).unit.app
                ((SheafOfModules.forget S.ringCatSheaf).obj F)).app (op U) a)) =
      (pullbackSectionHom T.obj.hom.hom F U ⊤ hX a :
        Γ((Scheme.Modules.pullback T.obj.hom.hom).obj F, ⊤)) := by
  refine Eq.trans
    (PresheafOfModules.naturality_apply (sectionsComparison B S hS F) j.op _) ?_
  refine Eq.trans (congrArg (fun z ↦ (sectionsPresheafOfModules B S hS F).map j.op z)
    (sectionsComparison_unit_app B S hS F U a)) ?_
  exact pullbackSectionsMap_pullbackSectionHom F ((toOver B S hS).map j) U
    (Scheme.Opens.top_le_ι_preimage le_rfl) hX a

/-- The comparison morphism is surjective at an affine object over an affine open of `S`. -/
theorem surjective_app_sectionsComparison (F : S.Modules) [F.IsQuasicoherent]
    {T : SmallEtale B S hS} {U : S.Opens} (hU : IsAffineOpen U)
    (hT : IsAffineOpen (⊤ : ((toScheme B S hS).obj T).Opens))
    (j : T ⟶ (opensToSmallEtale B S hS).obj U) :
    Function.Surjective (ModuleCat.Hom.hom ((sectionsComparison B S hS F).app (op T))) := by
  have hX : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ T.obj.hom.hom ⁻¹ᵁ U :=
    fun x _ ↦ BigEtaleOver.range_le_of_hom B S hS j.hom ⟨x, rfl⟩
  have hmem : ∀ a : Γ(F, U), ∃ x, ModuleCat.Hom.hom
      ((sectionsComparison B S hS F).app (op T)) x =
      (pullbackSectionHom T.obj.hom.hom F U ⊤ hX a :
        Γ((Scheme.Modules.pullback T.obj.hom.hom).obj F, ⊤)) :=
    fun a ↦ ⟨_, sectionsComparison_app_map_unit B S hS F j hX a⟩
  let Q : Submodule Γ((toScheme B S hS).obj T, ⊤)
      Γ((Scheme.Modules.pullback T.obj.hom.hom).obj F, ⊤) :=
    { carrier := {y | ∃ x, ModuleCat.Hom.hom
        ((sectionsComparison B S hS F).app (op T)) x = y}
      add_mem' := by
        rintro y z ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, (map_add _ p q).trans (congrArg₂ (· + ·) hp hq)⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro c y ⟨p, hp⟩
        refine ⟨(show (structureSheaf B S hS).obj.obj (op T) from c) • p, ?_⟩
        rw [map_smul, hp]
        rfl }
  have hle : Submodule.span Γ((toScheme B S hS).obj T, ⊤)
      (Set.range fun a : Γ(F, U) ↦
        pullbackSectionHom T.obj.hom.hom F U ⊤ hX a) ≤ Q :=
    Submodule.span_le.2 (by rintro z ⟨a, rfl⟩; exact hmem a)
  exact fun _ ↦ hle ((span_pullbackSection_eq_top T.obj.hom.hom F hU hT hX).ge Submodule.mem_top)

/-- The comparison morphism is surjective at an affine open of an object over an affine open of
`S`. -/
theorem surjective_app_sectionsComparison_openSubObj (F : S.Modules)
    [F.IsQuasicoherent] (T : SmallEtale B S hS) {V : T.obj.left.obj.Opens}
    (hV : IsAffineOpen V) {U : S.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ T.obj.hom.hom ⁻¹ᵁ U) :
    Function.Surjective (ModuleCat.Hom.hom
      ((sectionsComparison B S hS F).app (op (openSubObj B S hS T V)))) := by
  have : _root_.AlgebraicGeometry.IsAffine V.toScheme := hV
  refine surjective_app_sectionsComparison B S hS F hU (isAffineOpen_top V.toScheme)
    (homOfRangeLe B S hS U ?_)
  rintro x ⟨y, rfl⟩
  exact hVU y.2

/-- The comparison morphism is locally surjective for the small étale topology. -/
instance isLocallySurjective_sectionsComparison (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsLocallySurjective (topology B S hS)
      ((PresheafOfModules.toPresheaf (structureSheaf B S hS).obj).map
        (sectionsComparison B S hS F)) where
  imageSieve_mem {T} s := by
    refine (topology B S hS).superset_covering ?_
      (mem_topology_sieve₀_affineSubordinateCover B S hS T)
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    exact surjective_app_sectionsComparison_openSubObj B S hS F T i.down.1.2 i.down.2.1.2
      i.down.2.2 _

/-! ### The generators of the source of the comparison -/

/-- The pullback of `F` to the small étale site as a presheaf of modules. -/
private noncomputable abbrev pullbackPresheaf (F : S.Modules) :
    PresheafOfModules.{u} (structureSheaf B S hS).obj :=
  (PresheafOfModules.pullback.{u} (structureMap B S hS).hom).obj
    ((SheafOfModules.forget S.ringCatSheaf).obj F)

/-- The unit of the adjunction between pullback and pushforward of presheaves of modules, at `F`. -/
private noncomputable abbrev pullbackUnit (F : S.Modules) :
    (SheafOfModules.forget S.ringCatSheaf).obj F ⟶
      (PresheafOfModules.pushforward.{u} (structureMap B S hS).hom).obj
        (pullbackPresheaf B S hS F) :=
  (PresheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS).hom).unit.app
    ((SheafOfModules.forget S.ringCatSheaf).obj F)

/-- For an object `T` of the small étale site over an open `U` of `S`, the restriction to `T` of
the image of a section of `F` over `U` in the pullback of `F`. -/
private noncomputable abbrev pullbackUnitSection (F : S.Modules)
    {T : SmallEtale B S hS} {U : S.Opens} (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (a : Γ(F, U)) :
    (pullbackPresheaf B S hS F).obj (op T) :=
  (pullbackPresheaf B S hS F).map j.op ((pullbackUnit B S hS F).app (op U) a)

/-- For an object `T` of the small étale site over an open `U` of `S`, the map
`𝒪_S(U) ⟶ Γ(T, 𝒪_T)` of structure sheaves is the map on sections of the structure morphism of
`T`. -/
theorem structureSheaf_map_structureMap_app {T : SmallEtale B S hS} {U : S.Opens}
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (hX : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ T.obj.hom.hom ⁻¹ᵁ U) (r : Γ(S, U)) :
    (structureSheaf B S hS).obj.map j.op ((structureMap B S hS).hom.app (op U) r) =
      T.obj.hom.hom.appLE U ⊤ hX r := by
  have hLE : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (_ : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)),
      f.appLE ⊤ ⊤ ‹_› = f.appTop := fun f _ ↦ Scheme.Hom.appLE_eq_app f
  have e₁ : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := Scheme.Opens.top_le_ι_preimage le_rfl
  have e₂ : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ j.hom.left.hom ⁻¹ᵁ ⊤ := le_rfl
  have hgen : ∀ (f : ((toScheme B S hS).obj T) ⟶ S) (_ : T.obj.hom.hom = f)
      (h : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ f ⁻¹ᵁ U),
      f.appLE U ⊤ h = T.obj.hom.hom.appLE U ⊤ hX := by
    rintro f rfl h
    rfl
  have key : (Scheme.Opens.topIso U).inv ≫ (j.hom.left.hom).appTop =
      T.obj.hom.hom.appLE U ⊤ hX := by
    rw [← Scheme.Opens.ι_appLE_top U e₁, ← hLE (j.hom.left.hom) e₂]
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      (hgen _ (BigEtaleOver.hom_hom_eq B S hS j.hom) _)
  exact (CommRingCat.comp_apply _ _ r).symm.trans (ConcreteCategory.congr_hom key r)

/-- The sections over `T` of the pullback of `F`, as a module over the commutative ring
`Γ(T, 𝒪_T)`. -/
private noncomputable instance instModulePullbackPresheaf (F : S.Modules)
    (T : SmallEtale B S hS) :
    Module ↥Γ(T.obj.left.obj, ⊤) ↥((pullbackPresheaf B S hS F).obj (op T)) :=
  inferInstanceAs (Module ((structureSheaf B S hS).obj.obj (op T)) _)

/-- The image in the pullback of `F` of a multiple `r • a` of a section `a` is the multiple of
the image of `a` by the pullback of `r`. -/
private theorem pullbackUnitSection_smul (F : S.Modules)
    {T : SmallEtale B S hS} {U : S.Opens} (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (r : Γ(S, U)) (a : Γ(F, U)) :
    pullbackUnitSection B S hS F j (r • a) =
      (structureSheaf B S hS).obj.map j.op ((structureMap B S hS).hom.app (op U) r) •
        pullbackUnitSection B S hS F j a := by
  refine Eq.trans (congrArg (fun z ↦ (pullbackPresheaf B S hS F).map j.op z)
    (((pullbackUnit B S hS F).app (op U)).hom.map_smul r a)) ?_
  exact PresheafOfModules.map_smul (pullbackPresheaf B S hS F) j.op
    ((structureMap B S hS).hom.app (op U) r) ((pullbackUnit B S hS F).app (op U) a)

/-- The comparison morphism at an object `T`, as a morphism of modules over the commutative ring
`Γ(T, 𝒪_T)`. -/
private noncomputable def sectionsComparisonGamma (F : S.Modules) (T : SmallEtale B S hS) :
    ModuleCat.of Γ(T.obj.left.obj, ⊤) ((pullbackPresheaf B S hS F).obj (op T)) ⟶
      ModuleCat.of Γ(T.obj.left.obj, ⊤)
        Γ((Scheme.Modules.pullback T.obj.hom.hom).obj F, ⊤) :=
  ModuleCat.homEquiv.symm
    { toFun := fun x ↦ (sectionsComparison B S hS F).app (op T) x
      map_add' := fun x y ↦ map_add ((sectionsComparison B S hS F).app (op T)).hom x y
      map_smul' := fun c x ↦
        ((sectionsComparison B S hS F).app (op T)).hom.map_smul c x }

/-- An element of the span of a set of sections over the ring of sections of the structure sheaf
lies in its span over the commutative ring `Γ(T, 𝒪_T)`. -/
private theorem mem_span_gamma_of_mem_span (F : S.Modules)
    (T : SmallEtale B S hS) (G : Set ((pullbackPresheaf B S hS F).obj (op T)))
    {x : (pullbackPresheaf B S hS F).obj (op T)}
    (hx : x ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T)) G) :
    x ∈ Submodule.span Γ(T.obj.left.obj, ⊤) G := by
  exact Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span Γ(T.obj.left.obj, ⊤) G)
    (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ hp hq ↦ Submodule.add_mem _ hp hq) (fun c _ _ hp ↦ Submodule.smul_mem _ c hp)
    hx

/-- Let `T` be an affine object over an affine open `U` of `S`. The comparison morphism at `T` is
injective on the span of the images of the sections of `F` over `U`. -/
private theorem eq_zero_of_mem_span_pullbackUnitSection (F : S.Modules) [F.IsQuasicoherent]
    {T : SmallEtale B S hS} {U : S.Opens} (hU : IsAffineOpen U)
    (hT : IsAffineOpen (⊤ : ((toScheme B S hS).obj T).Opens))
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    {x : (pullbackPresheaf B S hS F).obj (op T)}
    (hx : x ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T))
      (Set.range fun a : Γ(F, U) ↦ pullbackUnitSection B S hS F j a))
    (hθ : (sectionsComparison B S hS F).app (op T) x = 0) : x = 0 := by
  have hX : (⊤ : ((toScheme B S hS).obj T).Opens) ≤ T.obj.hom.hom ⁻¹ᵁ U :=
    fun y _ ↦ BigEtaleOver.range_le_of_hom B S hS j.hom ⟨y, rfl⟩
  refine eq_zero_of_mem_span_of_app_eq_pullbackSection T.obj.hom.hom F hU hT hX
    (N := ModuleCat.of Γ(T.obj.left.obj, ⊤) ((pullbackPresheaf B S hS F).obj (op T)))
    (fun a ↦ pullbackUnitSection B S hS F j a) ?_ ?_
    (sectionsComparisonGamma B S hS F T) ?_
    (mem_span_gamma_of_mem_span B S hS F T _ hx) hθ
  · intro a b
    exact Eq.trans
      (congrArg (fun z ↦ (pullbackPresheaf B S hS F).map j.op z)
        (map_add ((pullbackUnit B S hS F).app (op U)).hom a b))
      (map_add ((pullbackPresheaf B S hS F).map j.op).hom _ _)
  · intro r a
    refine Eq.trans (pullbackUnitSection_smul B S hS F j r a) ?_
    exact congrArg (fun c ↦ c • pullbackUnitSection B S hS F j a)
      (structureSheaf_map_structureMap_app B S hS j hX r)
  · intro a
    exact (sectionsComparison_app_map_unit B S hS F j hX a).trans
      (pullbackSectionHom_apply T.obj.hom.hom F U ⊤ hX a)

/-- The restriction of `pullbackUnitSection` along a morphism of the small étale site. -/
private theorem pullbackUnitSection_map (F : S.Modules)
    {T T' : SmallEtale B S hS} (g : T' ⟶ T) {U : S.Opens}
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (j' : T' ⟶ (opensToSmallEtale B S hS).obj U) (a : Γ(F, U)) :
    (pullbackPresheaf B S hS F).map g.op (pullbackUnitSection B S hS F j a) =
      pullbackUnitSection B S hS F j' a := by
  have hj : g ≫ j = j' := Subsingleton.elim _ _
  refine Eq.trans
    (PresheafOfModules.map_comp_apply (pullbackPresheaf B S hS F) j.op g.op _).symm ?_
  exact congrArg (fun k : T' ⟶ (opensToSmallEtale B S hS).obj U ↦
    (pullbackPresheaf B S hS F).map k.op ((pullbackUnit B S hS F).app (op U) a)) hj

/-- The image of a section of `F` over `U` in the pullback of `F` depends only on its restriction
to a smaller open. -/
private theorem pullbackUnitSection_map_le (F : S.Modules)
    {T : SmallEtale B S hS} {U U' : S.Opens} (h : U' ≤ U)
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (j' : T ⟶ (opensToSmallEtale B S hS).obj U') (a : Γ(F, U)) :
    pullbackUnitSection B S hS F j'
        (((SheafOfModules.forget S.ringCatSheaf).obj F).map (homOfLE h).op a) =
      pullbackUnitSection B S hS F j a := by
  exact Eq.trans (congrArg (fun z ↦ (pullbackPresheaf B S hS F).map j'.op z)
    (PresheafOfModules.naturality_apply (pullbackUnit B S hS F) (homOfLE h).op a))
    (pullbackUnitSection_map B S hS F j' ((opensToSmallEtale B S hS).map (homOfLE h)) j a)

/-- The span of the images of the sections of `F` over `U` grows when the open `U` shrinks. -/
private theorem span_pullbackUnitSection_mono (F : S.Modules)
    {T : SmallEtale B S hS} {U U' : S.Opens} (h : U' ≤ U)
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (j' : T ⟶ (opensToSmallEtale B S hS).obj U') :
    Submodule.span ((structureSheaf B S hS).obj.obj (op T))
        (Set.range fun a : Γ(F, U) ↦ pullbackUnitSection B S hS F j a) ≤
      Submodule.span ((structureSheaf B S hS).obj.obj (op T))
        (Set.range fun a : Γ(F, U') ↦ pullbackUnitSection B S hS F j' a) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨a, rfl⟩
  exact Submodule.subset_span ⟨_, pullbackUnitSection_map_le B S hS F h j j' a⟩

/-- Restriction along a morphism of the small étale site maps the span of the images of the
sections of `F` over `U` to the span of these images. -/
private theorem map_mem_span_pullbackUnitSection (F : S.Modules)
    {T T' : SmallEtale B S hS} (g : T' ⟶ T) {U : S.Opens}
    (j : T ⟶ (opensToSmallEtale B S hS).obj U)
    (j' : T' ⟶ (opensToSmallEtale B S hS).obj U)
    {z : (pullbackPresheaf B S hS F).obj (op T)}
    (hz : z ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T))
      (Set.range fun a : Γ(F, U) ↦ pullbackUnitSection B S hS F j a)) :
    (pullbackPresheaf B S hS F).map g.op z ∈
      Submodule.span ((structureSheaf B S hS).obj.obj (op T'))
        (Set.range fun a : Γ(F, U) ↦ pullbackUnitSection B S hS F j' a) := by
  refine Submodule.span_induction
    (p := fun y _ ↦ (pullbackPresheaf B S hS F).map g.op y ∈
      Submodule.span ((structureSheaf B S hS).obj.obj (op T'))
        (Set.range fun a : Γ(F, U) ↦ pullbackUnitSection B S hS F j' a)) ?_ ?_ ?_ ?_ hz
  · rintro y ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, (pullbackUnitSection_map B S hS F g j j' a).symm⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  · intro c p _ hp
    rw [PresheafOfModules.map_smul]
    exact Submodule.smul_mem _ _ hp

/-- Every section over `T` of the pullback of `F` lies in the span of the images of the sections
of `F` over one open of `S`. -/
private theorem exists_mem_span_pullbackUnitSection (F : S.Modules)
    (T : SmallEtale B S hS) (x : (pullbackPresheaf B S hS F).obj (op T)) :
    ∃ (W : S.Opens) (g : T ⟶ (opensToSmallEtale B S hS).obj W),
      x ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T))
        (Set.range fun a : Γ(F, W) ↦ pullbackUnitSection B S hS F g a) := by
  have htop := PresheafOfModules.span_pullbackUnitGenerators_eq_top
    (structureMap B S hS).hom ((SheafOfModules.forget S.ringCatSheaf).obj F) (op T)
  refine Submodule.span_induction
    (p := fun y _ ↦ ∃ (W : S.Opens) (g : T ⟶ (opensToSmallEtale B S hS).obj W),
      y ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T))
        (Set.range fun a : Γ(F, W) ↦ pullbackUnitSection B S hS F g a))
    ?_ ?_ ?_ ?_ (htop.ge Submodule.mem_top)
  · rintro y ⟨W, g, a, rfl⟩
    exact ⟨W, g, Submodule.subset_span ⟨a, rfl⟩⟩
  · exact ⟨⊤, homOfRangeLe B S hS ⊤ (by simp), Submodule.zero_mem _⟩
  · rintro y z _ _ ⟨W₁, g₁, hy⟩ ⟨W₂, g₂, hz⟩
    have hr : Set.range ⇑T.obj.hom.hom ⊆ ((W₁ ⊓ W₂ : S.Opens) : Set S) :=
      Set.subset_inter (BigEtaleOver.range_le_of_hom B S hS g₁.hom)
        (BigEtaleOver.range_le_of_hom B S hS g₂.hom)
    exact ⟨W₁ ⊓ W₂, homOfRangeLe B S hS (W₁ ⊓ W₂) hr, Submodule.add_mem _
      (span_pullbackUnitSection_mono B S hS F inf_le_left g₁ _ hy)
      (span_pullbackUnitSection_mono B S hS F inf_le_right g₂ _ hz)⟩
  · rintro c y _ ⟨W, g, hy⟩
    exact ⟨W, g, Submodule.smul_mem _ c hy⟩

/-! ### Local injectivity -/

/-- For an open `W` of `S`, the family of the affine opens of an object `T` of the small étale
site over an affine open of `S` contained in `W`. -/
noncomputable def affineSubordinateCoverOver (T : SmallEtale B S hS) (W : S.Opens) :
    PreZeroHypercover.{u + 1} T where
  I₀ := ULift.{u + 1} (Σ V : T.obj.left.obj.affineOpens,
    {U : S.affineOpens // U.1 ≤ W ∧ V.1 ≤ T.obj.hom.hom ⁻¹ᵁ U.1})
  X i := openSubObj B S hS T i.down.1.1
  f i := openSubHom B S hS T i.down.1.1

/-- The affine opens of an object of the small étale site over affine opens of `S` inside `W`
cover it if its image lies in `W`. -/
theorem mem_topology_sieve₀_affineSubordinateCoverOver (T : SmallEtale B S hS)
    (W : S.Opens) (hW : Set.range ⇑T.obj.hom.hom ⊆ (W : Set S)) :
    (affineSubordinateCoverOver B S hS T W).sieve₀ ∈ topology B S hS T := by
  refine Precoverage.generate_mem_toGrothendieck
    (presieve₀_mem_precoverage_of_isOpenImmersion B S hS _ (fun x ↦ ?_)
      (fun i ↦ inferInstanceAs (IsOpenImmersion (i.down.1.1.ι))))
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (X := S) (x := T.obj.hom.hom.base x) (U := W) (hW ⟨x, rfl⟩)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (X := T.obj.left.obj) (x := x) (U := T.obj.hom.hom ⁻¹ᵁ U) hxU
  exact ⟨⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hUW, hVU⟩⟩, ⟨⟨x, hxV⟩, rfl⟩⟩

/-- Let `T` be an object of the small étale site and `V` an affine open of `T` over an affine open
`U` of `S`. A section over `T` in the span of the images of the sections of `F` over an open
containing `U` vanishes on `V` if its image under the comparison morphism is zero. -/
private theorem map_openSubHom_eq_zero (F : S.Modules) [F.IsQuasicoherent] {T : SmallEtale B S hS}
    {V : T.obj.left.obj.Opens} (hV : IsAffineOpen V) {U W : S.Opens} (hU : IsAffineOpen U)
    (hUW : U ≤ W) (hVU : V ≤ T.obj.hom.hom ⁻¹ᵁ U) (g : T ⟶ (opensToSmallEtale B S hS).obj W)
    {x : (pullbackPresheaf B S hS F).obj (op T)}
    (hx : x ∈ Submodule.span ((structureSheaf B S hS).obj.obj (op T))
      (Set.range fun a : Γ(F, W) ↦ pullbackUnitSection B S hS F g a))
    (h : (sectionsComparison B S hS F).app (op T) x = 0) :
    (pullbackPresheaf B S hS F).map (openSubHom B S hS T V).op x = 0 := by
  have : _root_.AlgebraicGeometry.IsAffine V.toScheme := hV
  have hr : Set.range ⇑(openSubObj B S hS T V).obj.hom.hom ⊆ (U : Set S) := by
    rintro z ⟨w, rfl⟩
    exact hVU w.2
  refine eq_zero_of_mem_span_pullbackUnitSection B S hS F hU
    (isAffineOpen_top V.toScheme) (homOfRangeLe B S hS U hr) ?_ ?_
  · exact span_pullbackUnitSection_mono B S hS F hUW (openSubHom B S hS T V ≫ g) _
      (map_mem_span_pullbackUnitSection B S hS F (openSubHom B S hS T V) g _ hx)
  · refine Eq.trans (PresheafOfModules.naturality_apply (sectionsComparison B S hS F)
      (openSubHom B S hS T V).op _) ?_
    exact (congrArg (fun z ↦ (sectionsPresheafOfModules B S hS F).map
      (openSubHom B S hS T V).op z) h).trans (map_zero _)

/-- The comparison morphism is locally injective for the small étale topology. -/
instance isLocallyInjective_sectionsComparison (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsLocallyInjective (topology B S hS)
      ((PresheafOfModules.toPresheaf (structureSheaf B S hS).obj).map
        (sectionsComparison B S hS F)) where
  equalizerSieve_mem {Zop} x y h := by
    let x' : (pullbackPresheaf B S hS F).obj Zop := x
    let y' : (pullbackPresheaf B S hS F).obj Zop := y
    have h' : (sectionsComparison B S hS F).app Zop x' =
        (sectionsComparison B S hS F).app Zop y' := h
    have hxy : (sectionsComparison B S hS F).app Zop (x' - y') = 0 :=
      (map_sub ((sectionsComparison B S hS F).app Zop).hom x' y').trans (sub_eq_zero_of_eq h')
    obtain ⟨W, g, hp⟩ := exists_mem_span_pullbackUnitSection B S hS F Zop.unop (x' - y')
    refine (topology B S hS).superset_covering ?_
      (mem_topology_sieve₀_affineSubordinateCoverOver B S hS Zop.unop W
        (BigEtaleOver.range_le_of_hom B S hS g.hom))
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    rintro ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hUW, hVU⟩⟩
    exact sub_eq_zero.1 ((map_sub ((pullbackPresheaf B S hS F).map
      (openSubHom B S hS (unop Zop) V).op).hom x' y').symm.trans
      (map_openSubHom_eq_zero B S hS F hV hU hUW hVU g hp hxy))

/-! ### Full faithfulness on quasi-coherent modules -/

/-- The sheafification of the comparison morphism at a quasi-coherent `𝒪_S`-module is an
isomorphism. -/
@[stacks 070S "(2), small étale site"]
theorem isIso_sheafification_map_sectionsComparison (F : S.Modules)
    [F.IsQuasicoherent] :
    IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (structureSheaf B S hS).obj)).map
      (sectionsComparison B S hS F)) := by
  have hW : (topology B S hS).W
      ((PresheafOfModules.toPresheaf (structureSheaf B S hS).obj).map
        (sectionsComparison B S hS F)) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  rw [GrothendieckTopology.W_iff] at hW
  exact (isIso_iff_of_reflects_iso
    ((PresheafOfModules.sheafification.{u} (𝟙 (structureSheaf B S hS).obj)).map
      (sectionsComparison B S hS F))
    (SheafOfModules.toSheaf (structureSheaf B S hS))).1 hW

/-- The unit of the adjunction of the associated module on the small étale site is an isomorphism at
a quasi-coherent `𝒪_S`-module. -/
private theorem isIso_unit_app_of_isQuasicoherent (F : S.Modules) [F.IsQuasicoherent] :
    IsIso ((associatedModuleAdjunction B S hS).unit.app F) := by
  let adjP := PresheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS).hom
  let adjS := PresheafOfModules.sheafificationAdjunction (𝟙 (structureSheaf B S hS).obj)
  have := isIso_sheafification_map_sectionsComparison B S hS F
  have hB : IsIso (adjS.unit.app (sectionsPresheafOfModules B S hS F)) :=
    isIso_sheafificationAdjunction_unit_app B S hS _ (isSheaf_sectionsPresheafOfModules B S hS F)
  have hA := isIso_sectionsUnit B S hS F
  have hkey := Adjunction.unit_comp_map_unit_comp adjP adjS
    ((SheafOfModules.forget S.ringCatSheaf).obj F) (sectionsComparison B S hS F)
    (unit_comp_map_sectionsComparison B S hS F)
  have h : IsIso ((SheafOfModules.forget S.ringCatSheaf).map
      ((SheafOfModules.PullbackConstruction.adjunction.{u} (structureMap B S hS)).unit.app F)) :=
    (IsIso.of_isIso_fac_right hkey :)
  exact Adjunction.isIso_unit_app_of_isIso_unit_app
    (SheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS))
    (SheafOfModules.PullbackConstruction.adjunction.{u} (structureMap B S hS)) F
    (isIso_of_reflects_iso _ (SheafOfModules.forget S.ringCatSheaf))

/-- The unit of the adjunction of the associated module on the small étale site is an isomorphism at
every object of the category of quasi-coherent `𝒪_S`-modules. -/
theorem unitIsoOnQuasicoherent
    (M : (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory) :
    IsIso ((associatedModuleAdjunction B S hS).unit.app M.obj) :=
  have : M.obj.IsQuasicoherent := M.property
  isIso_unit_app_of_isQuasicoherent B S hS M.obj

/-- The functor `𝓕 ↦ 𝓕^a` on quasi-coherent `𝒪_S`-modules is full. -/
instance full_associatedModuleQcoh' : (associatedModuleQcoh B S hS).Full :=
  (associatedModuleAdjunction B S hS).full_comp_L_of_isIso_unit_app
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι (ObjectProperty.full_ι _)
    (unitIsoOnQuasicoherent B S hS)

/-- The functor `𝓕 ↦ 𝓕^a` on quasi-coherent `𝒪_S`-modules is faithful. -/
instance faithful_associatedModuleQcoh' : (associatedModuleQcoh B S hS).Faithful :=
  (associatedModuleAdjunction B S hS).faithful_comp_L_of_mono_unit_app
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι (ObjectProperty.faithful_ι _) fun M ↦
      have := unitIsoOnQuasicoherent B S hS M
      inferInstanceAs (Mono ((associatedModuleAdjunction B S hS).unit.app M.obj))

/-- The functor `𝓕 ↦ 𝓕^a` from the quasi-coherent `𝒪_S`-modules to the modules on the small étale
site of `S` is fully faithful. -/
@[stacks 0GN7 "small étale site", stacks 06VE "(1), small étale site"]
noncomputable def fullyFaithfulAssociatedModuleQcoh' :
    (associatedModuleQcoh B S hS).FullyFaithful :=
  .ofFullyFaithful _

end AlgebraicGeometry.SmallEtale

end
