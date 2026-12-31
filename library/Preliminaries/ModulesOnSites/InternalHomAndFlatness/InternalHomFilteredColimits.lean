/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFilteredColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import Preliminaries.SheavesOfModules.TensorExactness

/-!
# The internal Hom from a finitely presented module commutes with filtered colimits

## References

* [Stacks Project, Tag 0GMZ](https://stacks.math.columbia.edu/tag/0GMZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules.InternalHom

/-! ### Two categorical steps -/

section Comparison

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- If `ρ` preserves the colimit of `D ⋙ H` and `H ⋙ ρ` that of `D`, then `ρ` inverts
`colim (D ⋙ H) ⟶ H (colim D)`. -/
theorem isIso_map_colimitPost {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {B' : Type u₃} [Category.{v₃} B'] {K : Type u₄} [Category.{v₄} K]
    (D : K ⥤ A) (H : A ⥤ B) (ρ : B ⥤ B')
    [HasColimit D] [HasColimit (D ⋙ H)] [HasColimit ((D ⋙ H) ⋙ ρ)]
    [PreservesColimit (D ⋙ H) ρ] [PreservesColimit D (H ⋙ ρ)] :
    IsIso (ρ.map (colimit.post D H)) := by
  have h := colimit.post_post D H ρ
  have h₂ : IsIso (colimit.post D (H ⋙ ρ)) := inferInstance
  exact (isIso_comp_left_iff (colimit.post (D ⋙ H) ρ) _).1 (h ▸ h₂)

variable {M : Type u₁} [Category.{v₁} M] [Preadditive M]
variable {K : Type u₂} [Category.{v₂} K] [HasColimitsOfShape K M]

omit [Preadditive M] in
/-- The morphism `colim (D ⋙ H) ⟶ H (colim D)` is natural in `H`. -/
theorem colimitPost_naturality (D : K ⥤ M) {H₀ H₁ : M ⥤ M} (β : H₀ ⟶ H₁) :
    (colim : (K ⥤ M) ⥤ M).map (Functor.whiskerLeft D β) ≫ colimit.post D H₁ =
      colimit.post D H₀ ≫ β.app (colimit D) := by
  apply colimit.hom_ext
  intro k
  rw [← Category.assoc, ← Category.assoc]
  change (colimit.ι (D ⋙ H₀) k ≫ colimMap (Functor.whiskerLeft D β)) ≫ colimit.post D H₁ = _
  rw [ι_colimMap, colimit.ι_post, Category.assoc, colimit.ι_post]
  exact (β.naturality (colimit.ι D k)).symm

/-- The kernel of a transformation of functors that preserve colimits of shape `K` preserves them,
if they commute with kernels. -/
theorem isIso_colimitPost_of_isKernel [Balanced M]
    [Functor.PreservesZeroMorphisms (colim : (K ⥤ M) ⥤ M)]
    (D : K ⥤ M) {H₀ H₁ H₂ : M ⥤ M} (β : H₀ ⟶ H₁) (α : H₁ ⟶ H₂)
    (hw : ∀ G, β.app G ≫ α.app G = 0)
    (hker : ∀ G, IsLimit (KernelFork.ofι (β.app G) (hw G)))
    [PreservesLimit (parallelPair (Functor.whiskerLeft D α) 0) (colim : (K ⥤ M) ⥤ M)]
    [PreservesColimitsOfShape K H₁] [PreservesColimitsOfShape K H₂] :
    IsIso (colimit.post D H₀) := by
  have hwW : Functor.whiskerLeft D β ≫ Functor.whiskerLeft D α = 0 := by
    ext k
    exact hw (D.obj k)
  have L : IsLimit (KernelFork.ofι (Functor.whiskerLeft D β) hwW) :=
    evaluationJointlyReflectsLimits _ (fun k ↦
      (isLimitMapConeForkEquiv' ((CategoryTheory.evaluation K M).obj k) hwW).symm (hker (D.obj k)))
  have L' := isLimitForkMapOfIsLimit' (colim : (K ⥤ M) ⥤ M) hwW L
  have s₁ := colimitPost_naturality D β
  have s₂ := colimitPost_naturality D α
  have hmβ : Mono (β.app (colimit D)) := mono_of_isLimit_fork (hker (colimit D))
  have hmc : Mono ((colim : (K ⥤ M) ⥤ M).map (Functor.whiskerLeft D β)) :=
    mono_of_isLimit_fork L'
  have hi₁ : IsIso (colimit.post D H₁) := inferInstance
  have hi₂ : IsIso (colimit.post D H₂) := inferInstance
  have hcond : (β.app (colimit D) ≫ inv (colimit.post D H₁)) ≫
      (colim : (K ⥤ M) ⥤ M).map (Functor.whiskerLeft D α) = 0 := by
    have h : inv (colimit.post D H₁) ≫
        (colim : (K ⥤ M) ⥤ M).map (Functor.whiskerLeft D α) =
        α.app (colimit D) ≫ inv (colimit.post D H₂) := by
      rw [IsIso.eq_comp_inv, Category.assoc, s₂, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, h, ← Category.assoc, hw (colimit D), zero_comp]
  obtain ⟨ψ, hψ⟩ := KernelFork.IsLimit.lift' L' _ hcond
  rw [Fork.ι_ofι] at hψ
  refine ⟨ψ, ?_, ?_⟩
  · rw [← cancel_mono ((colim : (K ⥤ M) ⥤ M).map (Functor.whiskerLeft D β)),
      Category.assoc, hψ, Category.id_comp, ← Category.assoc, ← s₁, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [← cancel_mono (β.app (colimit D)), Category.assoc, s₁.symm, Category.id_comp,
      ← Category.assoc, hψ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Comparison

/-! ### Precomposition in the first variable, as a natural transformation -/

section NatLeft

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (O : Sheaf J CommRingCat.{u})

/-- The natural transformation `Hom(F', -) ⟶ Hom(F, -)` of `f : F ⟶ F'`. -/
@[sga "4 IV 12.2" "Bifunctoriality"]
noncomputable def internalHomNatLeft
    {F F' : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (f : F ⟶ F') :
    internalHomSecondFunctor.{u, u, u, u} J O F' ⟶
      internalHomSecondFunctor.{u, u, u, u} J O F where
  app G := ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapLeft O.obj f.val⟩
  naturality _ _ _ := by ext; rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomNatLeft` respects identities. -/
theorem internalHomNatLeft_id
    (F : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    internalHomNatLeft J O (𝟙 F) = 𝟙 _ := by
  ext; rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomNatLeft` respects composition. -/
theorem internalHomNatLeft_comp
    {F F' F'' : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (f : F ⟶ F') (g : F' ⟶ F'') :
    internalHomNatLeft J O (f ≫ g) = internalHomNatLeft J O g ≫ internalHomNatLeft J O f := by
  ext; rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomNatLeft` is additive. -/
theorem internalHomNatLeft_add
    {F F' : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (f g : F ⟶ F') :
    internalHomNatLeft J O (f + g) = internalHomNatLeft J O f + internalHomNatLeft J O g := by
  ext G : 2
  apply _root_.SheafOfModules.hom_ext
  apply _root_.PresheafOfModules.hom_ext
  intro V
  have hrestr : (_root_.restrFun O.obj V.unop).map (f + g).val =
      (_root_.restrFun O.obj V.unop).map f.val +
        (_root_.restrFun O.obj V.unop).map g.val := by
    ext; rfl
  ext a
  exact (congrArg (fun φ ↦ φ ≫ a) hrestr).trans (Preadditive.add_comp _ _ _ _ _ _)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomNatLeft` takes zero to zero. -/
theorem internalHomNatLeft_zero
    (F F' : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    internalHomNatLeft J O (0 : F ⟶ F') = 0 := by
  simpa using internalHomNatLeft_add J O (0 : F ⟶ F') 0

/-- `internalHomNatLeft` at `G`, as an additive map. -/
noncomputable def internalHomNatLeftAppAddHom
    (F F' G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    (F ⟶ F') →+ ((internalHomSecondFunctor.{u, u, u, u} J O F').obj G ⟶
      (internalHomSecondFunctor.{u, u, u, u} J O F).obj G) where
  toFun f := (internalHomNatLeft J O f).app G
  map_zero' := by rw [internalHomNatLeft_zero]; rfl
  map_add' f g := by rw [internalHomNatLeft_add]; rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomNatLeft` respects finite sums. -/
theorem internalHomNatLeft_app_sum
    {F F' : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    {ι : Type*} (s : Finset ι) (c : ι → (F ⟶ F'))
    (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    ∑ i ∈ s, (internalHomNatLeft J O (c i)).app G =
      (internalHomNatLeft J O (∑ i ∈ s, c i)).app G :=
  (map_sum (internalHomNatLeftAppAddHom J O F F' G) c s).symm

end NatLeft

/-! ### The case of a global finite presentation -/

section SmallSite

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)

/-- The site is essentially small. -/
local instance essentiallySmallSite_filteredColimits : EssentiallySmall.{u} C :=
  essentiallySmallSelf.{u, u, u} C

/-- Presheaves of abelian groups have a sheafification. -/
local instance hasSheafifyAbelian_filteredColimits : HasSheafify J AddCommGrpCat.{u} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u, u, u} J

/-- Sheafification inverts the locally bijective morphisms. -/
local instance wEqualsLocallyBijectiveAbelian_filteredColimits :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u, u + 1, u} J

variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (O : Sheaf J CommRingCat.{u})

open DCAG.AlgebraicGeometry.InternalHomLocalKernel

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor

/-- The functor `Hom(O, -)` is the identity. -/
noncomputable def unitInternalHomNatIso :
    internalHomSecondFunctor.{u, u, u, u} J O
        (_root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ≅ 𝟭 _ :=
  eqToIso (congrArg (internalHomSecondFunctor.{u, u, u, u} J O)
      (_root_.SheafOfModules.tensorUnit_sheafTensor O).symm) ≪≫
    unitSheafInternalHomNatIso O

variable (I : Type u) [Finite I]

/-- The finite coproducts of copies of `O` are biproducts. -/
local instance hasBiproduct_unit :
    HasBiproduct (fun _ : I ↦
      _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
  HasBiproduct.of_hasProduct _

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- A free sheaf of modules is the coproduct of copies of `O`. -/
theorem free_eq_sigma :
    (_root_.SheafOfModules.free I :
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) =
      ∐ fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) :=
  rfl

/-- The projections of `O^I`. -/
noncomputable def freeInternalHomProj (i : I) :
    (∐ fun _ : I ↦
      _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ⟶
      _root_.SheafOfModules.unit _ :=
  (biproduct.isoCoproduct (fun _ : I ↦ _root_.SheafOfModules.unit
    ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))).inv ≫ biproduct.π _ i

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- An inclusion of `O^I` followed by a projection. -/
theorem ι_comp_freeInternalHomProj (i j : I) :
    Sigma.ι (fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) j ≫
        freeInternalHomProj J O I i =
      biproduct.ι (fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) j ≫
        biproduct.π _ i := by
  have h : Sigma.ι (fun _ : I ↦
      _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) j ≫
      (biproduct.isoCoproduct _).inv =
      biproduct.ι (fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) j := by
    simp
  rw [freeInternalHomProj, ← Category.assoc, h]

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The sum of the projections followed by the inclusions is the identity. -/
theorem sum_freeInternalHomProj_comp_ι [Fintype I] :
    ∑ i : I, freeInternalHomProj J O I i ≫
        Sigma.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i =
      𝟙 (∐ fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) := by
  have hι (i : I) :
      biproduct.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i ≫
        (biproduct.isoCoproduct _).hom =
      Sigma.ι (fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i := by
    simp
  have h (i : I) : freeInternalHomProj J O I i ≫
      Sigma.ι (fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i =
      (biproduct.isoCoproduct _).inv ≫
        (biproduct.π (fun _ : I ↦
            _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i ≫
          biproduct.ι (fun _ : I ↦
            _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i) ≫
          (biproduct.isoCoproduct _).hom := by
    conv_lhs => rw [← hι i]
    rw [freeInternalHomProj]
    simp only [Category.assoc]
  have htot : ∑ i : I,
      biproduct.π (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i ≫
        biproduct.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i =
      𝟙 (⨁ fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
    IsBilimit.total (biproduct.isBilimit _)
  rw [Finset.sum_congr rfl (fun i _ ↦ h i), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    htot, Category.id_comp, Iso.inv_hom_id]

/-- The inclusions `G ⟶ Hom(O^I, G)`. -/
noncomputable def freeInternalHomInj (i : I) :
    𝟭 (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ⟶
      internalHomSecondFunctor.{u, u, u, u} J O
        (∐ fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
  (unitInternalHomNatIso J O).inv ≫ internalHomNatLeft J O (freeInternalHomProj J O I i)

/-- The projections `Hom(O^I, G) ⟶ G`. -/
noncomputable def freeInternalHomEval (i : I) :
    internalHomSecondFunctor.{u, u, u, u} J O
        (∐ fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ⟶
      𝟭 (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
  internalHomNatLeft J O (Sigma.ι (fun _ : I ↦
    _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) i) ≫
      (unitInternalHomNatIso J O).hom

/-- The object `Hom(O^I, G)` with its inclusions and projections. -/
noncomputable def freeInternalHomBicone
    (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    Limits.Bicone (fun _ : I ↦ G) where
  pt := (internalHomSecondFunctor.{u, u, u, u} J O
    (∐ fun _ : I ↦
      _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))).obj G
  π i := (freeInternalHomEval J O I i).app G
  ι i := (freeInternalHomInj J O I i).app G
  ι_π := by
    classical
    intro j j'
    have hmid : (internalHomNatLeft J O (freeInternalHomProj J O I j)).app G ≫
        (internalHomNatLeft J O (Sigma.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
            j')).app G =
        (internalHomNatLeft J O (Sigma.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) j' ≫
            freeInternalHomProj J O I j)).app G := by
      rw [internalHomNatLeft_comp]; rfl
    change ((unitInternalHomNatIso J O).inv.app G ≫
        (internalHomNatLeft J O (freeInternalHomProj J O I j)).app G) ≫
      ((internalHomNatLeft J O _).app G ≫ (unitInternalHomNatIso J O).hom.app G) = _
    rw [Category.assoc,
      ← Category.assoc ((internalHomNatLeft J O (freeInternalHomProj J O I j)).app G), hmid,
      ι_comp_freeInternalHomProj]
    by_cases h : j = j'
    · subst h
      rw [biproduct.ι_π_self, internalHomNatLeft_id]
      simp
    · rw [biproduct.ι_π_ne _ (Ne.symm h), internalHomNatLeft_zero]
      simp [h]

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The sum of the projections of `Hom(O^I, G)` followed by the inclusions is the identity. -/
theorem freeInternalHomBicone_total [Fintype I]
    (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    ∑ i : I, (freeInternalHomBicone J O I G).π i ≫ (freeInternalHomBicone J O I G).ι i =
      𝟙 (freeInternalHomBicone J O I G).pt := by
  have h (i : I) :
      (freeInternalHomBicone J O I G).π i ≫ (freeInternalHomBicone J O I G).ι i =
      (internalHomNatLeft J O (freeInternalHomProj J O I i ≫
        Sigma.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
            i)).app G := by
    change ((internalHomNatLeft J O _).app G ≫ (unitInternalHomNatIso J O).hom.app G) ≫
      ((unitInternalHomNatIso J O).inv.app G ≫ (internalHomNatLeft J O _).app G) = _
    rw [Category.assoc, ← Category.assoc ((unitInternalHomNatIso J O).hom.app G),
      Iso.hom_inv_id_app, Category.id_comp, internalHomNatLeft_comp]
    rfl
  have key : ∑ i : I, (internalHomNatLeft J O (freeInternalHomProj J O I i ≫
        Sigma.ι (fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
            i)).app G =
      𝟙 ((internalHomSecondFunctor.{u, u, u, u} J O
        (∐ fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))).obj
          G) := by
    rw [internalHomNatLeft_app_sum, sum_freeInternalHomProj_comp_ι]
    exact congrArg (·.app G) (internalHomNatLeft_id ..)
  exact (Finset.sum_congr rfl (fun i _ ↦ h i)).trans key

/-- The isomorphism `∐_I G ≅ Hom(O^I, G)`. -/
noncomputable def freeInternalHomIso
    (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    (Functor.const (Discrete I) ⋙ colim :
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
          SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)).obj G ≅
      (internalHomSecondFunctor.{u, u, u, u} J O
        (∐ fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))).obj
          G :=
  letI := Fintype.ofFinite I
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit ((Functor.const (Discrete I)).obj G))
    (isBilimitOfTotal _ (freeInternalHomBicone_total J O I G)).isColimit

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `freeInternalHomIso` respects the inclusions. -/
theorem ι_freeInternalHomIso_hom
    (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
    (i : Discrete I) :
    colimit.ι ((Functor.const (Discrete I)).obj G) i ≫ (freeInternalHomIso J O I G).hom =
      (freeInternalHomInj J O I i.as).app G :=
  colimit.ι_desc _ _

/-- The isomorphism `∐_I G ≅ Hom(O^I, G)`, natural in `G`. -/
@[ega "0 5.4.2" "more general"]
noncomputable def freeInternalHomNatIso :
    (Functor.const (Discrete I) ⋙ colim :
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
          SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ≅
      internalHomSecondFunctor.{u, u, u, u} J O
        (∐ fun _ : I ↦
          _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
  NatIso.ofComponents (freeInternalHomIso J O I) (by
    intro G G' g
    apply colimit.hom_ext
    intro i
    have hmap : (Functor.const (Discrete I) ⋙ colim :
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
          SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)).map g =
        colimMap ((Functor.const (Discrete I)).map g) := rfl
    rw [← Category.assoc, ← Category.assoc, hmap, ι_colimMap, Category.assoc,
      ι_freeInternalHomIso_hom, ι_freeInternalHomIso_hom]
    exact (freeInternalHomInj J O I i.as).naturality g)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The functor `Hom(O^I, -)` preserves colimits. -/
theorem preservesColimits_internalHomSecondFunctor_free (K : Type u) [Category.{u} K] :
    PreservesColimitsOfShape K (internalHomSecondFunctor.{u, u, u, u} J O
      (∐ fun _ : I ↦
        _root_.SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))) :=
  have hadj : (Functor.const (Discrete I) ⋙ colim :
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) ⊣
      (Functor.const (Discrete I) ⋙ lim) :=
    Adjunction.comp constLimAdj colimConstAdj
  have : PreservesColimitsOfSize.{u, u} (Functor.const (Discrete I) ⋙ colim :
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) ⥤
        SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :=
    hadj.leftAdjoint_preservesColimits
  preservesColimitsOfShape_of_natIso (freeInternalHomNatIso J O I)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- If `F` has a finite presentation, then `Hom(F, -)` commutes with filtered colimits. -/
theorem isIso_colimitPost_of_presentation
    {F : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)}
    (P : F.Presentation) (hP : P.IsFinite)
    {K : Type u} [Category.{u} K] [IsFiltered K]
    (D : K ⥤ SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    IsIso (colimit.post D (internalHomSecondFunctor.{u, u, u, u} J O F)) := by
  have _ := hP
  have _ : Fintype P.generators.I := Fintype.ofFinite _
  have _ : Fintype P.relations.I := Fintype.ofFinite _
  set b := P.generators.π with hb
  set a := P.relations.π ≫ kernel.ι P.generators.π with ha
  have hab : a ≫ b = 0 := by rw [ha, hb]; simp
  have hw (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
      (internalHomNatLeft J O b).app G ≫ (internalHomNatLeft J O a).app G = 0 := by
    rw [← NatTrans.comp_app, ← internalHomNatLeft_comp, hab]
    exact congrArg (·.app G) (internalHomNatLeft_zero ..)
  have hS : (ShortComplex.mk a b hab).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    have h : kernel.lift b a hab = P.relations.π := by
      apply (cancel_mono (kernel.ι b)).1
      rw [kernel.lift_ι, ha]
    rw [h]
    infer_instance
  have hker (G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
      IsLimit (KernelFork.ofι ((internalHomNatLeft J O b).app G) (hw G)) := by
    have _ := sheafInternalHomMapLeft_mono_of_epi J O (G := G) b
    have hex := sheafInternalHomMapLeft_exact_of_exact_epi J O (ShortComplex.mk a b hab) G hS
    exact hex.choose_spec.fIsKernel
  have hfree (n : Type u) [Finite n] : PreservesColimitsOfShape K
      (internalHomSecondFunctor.{u, u, u, u} J O (_root_.SheafOfModules.free n)) := by
    rw [free_eq_sigma]
    exact preservesColimits_internalHomSecondFunctor_free J O n K
  have _ := hfree P.generators.I
  have _ := hfree P.relations.I
  exact isIso_colimitPost_of_isKernel D (internalHomNatLeft J O b)
    (internalHomNatLeft J O a) hw hker

/-! ### Restriction to a localized site -/

variable (X : RingedSite.{u, u, u})

/-- The functor `Hom(F, -)` commutes with restriction to `U`. -/
noncomputable def internalHomOverNatIso (U : X.C)
    (F : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    internalHomSecondFunctor.{u, u, u, u} X.J X.O F ⋙
        _root_.SheafOfModules.overFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U ≅
      _root_.SheafOfModules.overFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U ⋙
        internalHomSecondFunctor.{u, u, u, u} (X.J.over U) (X.O.over U) (F.over U) :=
  NatIso.ofComponents (fun G ↦ sheafInternalHomOverIso X U F G) (by intros; ext; rfl)

/-- If `F|_U` has a finite presentation, then `Hom(F, -)` commutes with filtered colimits on `U`. -/
private theorem isIso_overFunctor_map_colimitPost
    (F : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) {U : X.C}
    (P : (F.over U).Presentation) (hPfin : P.IsFinite) {K : Type u} [Category.{u} K] [IsFiltered K]
    (D : K ⥤ SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    IsIso ((_root_.SheafOfModules.overFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U).map
        (colimit.post D (internalHomSecondFunctor.{u, u, u, u} X.J X.O F))) := by
  have hρ : PreservesColimitsOfSize.{u, u} (_root_.SheafOfModules.overFunctor
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U) :=
    DCAG.SheafOfModules.preservesColimits_overFunctor_of_small _ U
  have hsl : IsIso (colimit.post (D ⋙ _root_.SheafOfModules.overFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U)
      (internalHomSecondFunctor.{u, u, u, u} (X.J.over U) (X.O.over U) (F.over U))) :=
    isIso_colimitPost_of_presentation (X.J.over U) (X.O.over U) P hPfin _
  have _ : PreservesColimit (D ⋙ _root_.SheafOfModules.overFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U)
      (internalHomSecondFunctor.{u, u, u, u} (X.J.over U) (X.O.over U)
        (F.over U)) :=
    preservesColimit_of_isIso_post _ _
  have _ : PreservesColimit D
      (_root_.SheafOfModules.overFunctor
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U) :=
    hρ.preservesColimitsOfShape.preservesColimit
  have hcomp : PreservesColimit D
      (_root_.SheafOfModules.overFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U ⋙
        internalHomSecondFunctor.{u, u, u, u} (X.J.over U) (X.O.over U)
          (F.over U)) :=
    comp_preservesColimit _ _
  have _ : PreservesColimit D
      (internalHomSecondFunctor.{u, u, u, u} X.J X.O F ⋙
        _root_.SheafOfModules.overFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U) :=
    (preservesColimit_iff_of_natIso D (internalHomOverNatIso X U F)).2 hcomp
  exact isIso_map_colimitPost D (internalHomSecondFunctor.{u, u, u, u} X.J X.O F)
    (_root_.SheafOfModules.overFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U)

/-- If `F` is of finite presentation, then `Hom(F, -)` commutes with filtered colimits. -/
@[stacks 0GMZ]
theorem internalHomSecondFunctor_preservesFilteredColimits
    (F : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    [F.IsFinitePresentation]
    (K : Type u) [Category.{u} K] [IsFiltered K] :
    PreservesColimitsOfShape K (internalHomSecondFunctor.{u, u, u, u} X.J X.O F) := by
  obtain ⟨ι, U, hU, hP⟩ :=
    (DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_finite_presentations F).1
      ‹F.IsFinitePresentation›
  refine ⟨fun {D} ↦ ?_⟩
  have hiso : IsIso (colimit.post D (internalHomSecondFunctor.{u, u, u, u} X.J X.O F)) := by
    refine DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hU _ (fun i ↦ ?_)
    obtain ⟨P, hPfin⟩ := hP i
    exact isIso_overFunctor_map_colimitPost X F P hPfin D
  exact preservesColimit_of_isIso_post _ _

end SmallSite

end DCAG.SheafOfModules.InternalHom
