/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedBaseChangeCompExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedBaseChangeComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsModelComp
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing

/-!
# Exact composition of affine base change isomorphisms

The affine pullback isomorphisms `g^*(M^~) ≅ (R' ⊗_R M)^~` are normalized at `M = R` by the
identification `g^*𝒪 ≅ 𝒪` of Stacks 03LU. This file proves the ingredients of their exact
composition law: that identification, built by corepresentability, is compatible with the
composition law of inverse images of modules, and a path of normalized edges is normalized. The two
module-level paths around a commutative square of affines are then equal, and the derived base
change isomorphisms compose exactly around the square.

## Main results

* `MorphismOfTopoi.pushforwardTerminalHomEquiv_comp_app`: global sections of a direct image do not
  see a comparison of direct images.
* `MorphismOfTopoi.comp_pushforwardTerminalHomEquiv`: global sections of the direct image along a
  composite are read twice.
* `CategoryTheory.Adjunction.unit_comp_leftAdjointCompIso`: corepresented units compose.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v u v' u' v'' u''

namespace MorphismOfTopoi

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {D' : Type u''} [Category.{v''} D'] {K' : GrothendieckTopology D'}

/-- **Global sections of a direct image do not see a comparison of direct images**: for two
morphisms of topoi and any natural transformation `τ` between their direct images,
`pushforwardTerminalHomEquiv` takes `c ≫ τ` to the image of `c`. The terminal sheaf has only one
morphism into the inverse image of the terminal sheaf. -/
theorem pushforwardTerminalHomEquiv_comp_app
    (g₁ g₂ : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (τ : g₁.pushforward ⟶ g₂.pushforward) (E : Sheaf J (Type w))
    (c : ⊤_ (Sheaf K (Type w')) ⟶ g₁.pushforward.obj E) :
    g₂.pushforwardTerminalHomEquiv E (c ≫ τ.app E) = g₁.pushforwardTerminalHomEquiv E c := by
  obtain ⟨σ, rfl⟩ := (conjugateEquiv g₁.adj g₂.adj).surjective τ
  have h : (g₂.adj.homEquiv _ E).symm (c ≫ (conjugateEquiv g₁.adj g₂.adj σ).app E) =
      σ.app _ ≫ (g₁.adj.homEquiv _ E).symm c := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      Category.assoc, conjugateEquiv_counit, NatTrans.naturality_assoc]
  have hT : IsTerminal (g₁.inverseImage.obj (⊤_ (Sheaf K (Type w')))) :=
    terminalIsTerminal.ofIso (inverseImageTerminalIso g₁).symm
  change (inverseImageTerminalIso g₂).inv ≫ (g₂.adj.homEquiv _ E).symm (c ≫ _) =
    (inverseImageTerminalIso g₁).inv ≫ (g₁.adj.homEquiv _ E).symm c
  rw [h, ← Category.assoc, hT.hom_ext ((inverseImageTerminalIso g₂).inv ≫ σ.app _)
    (inverseImageTerminalIso g₁).inv]

/-- **Global sections of the direct image along a composite of morphisms of topoi** are read in
two steps. -/
theorem comp_pushforwardTerminalHomEquiv
    (g : MorphismOfTopoi (Sheaf K (Type w')) (Sheaf K' (Type w'')))
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) (E : Sheaf J (Type w))
    (c : ⊤_ (Sheaf K' (Type w'')) ⟶ g.pushforward.obj (f.pushforward.obj E)) :
    (g.comp f).pushforwardTerminalHomEquiv E c =
      f.pushforwardTerminalHomEquiv E (g.pushforwardTerminalHomEquiv _ c) := by
  have hT : IsTerminal (f.inverseImage.obj (g.inverseImage.obj (⊤_ (Sheaf K' (Type w''))))) :=
    terminalIsTerminal.ofIso (f.inverseImage.mapIso (inverseImageTerminalIso g) ≪≫
      inverseImageTerminalIso f).symm
  change (inverseImageTerminalIso (g.comp f)).inv ≫ ((g.adj.comp f.adj).homEquiv _ E).symm c =
    (inverseImageTerminalIso f).inv ≫ (f.adj.homEquiv _ E).symm
      ((inverseImageTerminalIso g).inv ≫ (g.adj.homEquiv _ _).symm c)
  rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_left_symm, ← Category.assoc]
  congr 1
  exact hT.hom_ext _ _

end MorphismOfTopoi

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  {L₁ : C₀ ⥤ C₁} {R₁ : C₁ ⥤ C₀} (adj₁ : L₁ ⊣ R₁) {L₂ : C₁ ⥤ C₂} {R₂ : C₂ ⥤ C₁}
  (adj₂ : L₂ ⊣ R₂) {L : C₀ ⥤ C₂} {R : C₂ ⥤ C₀} (adj : L ⊣ R) (e : R₂ ⋙ R₁ ≅ R)

/-- Transposing along `L ⊣ R` is transposing twice, through `leftAdjointCompIso`. -/
theorem homEquiv_eq_leftAdjointCompIso {X : C₀} {Y : C₂} (q : L.obj X ⟶ Y) :
    adj.homEquiv X Y q = adj₁.homEquiv X _ (adj₂.homEquiv _ Y
      ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q)) ≫ e.hom.app Y := by
  rw [← Equiv.eq_symm_apply]
  have h₂ : (leftAdjointCompIso adj₁ adj₂ adj e).inv.app X ≫
      ((adj₁.comp adj₂).homEquiv X Y).symm (adj₁.homEquiv X _ (adj₂.homEquiv _ Y
        ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q))) =
      (adj.homEquiv X Y).symm (adj₁.homEquiv X _ (adj₂.homEquiv _ Y
        ((leftAdjointCompIso adj₁ adj₂ adj e).hom.app X ≫ q)) ≫
        (conjugateEquiv (adj₁.comp adj₂) adj (leftAdjointCompIso adj₁ adj₂ adj e).inv).app Y) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      Category.assoc, conjugateEquiv_counit]
    exact (NatTrans.naturality_assoc _ _ _).symm
  rw [conjugateEquiv_leftAdjointCompIso_inv] at h₂
  rw [← h₂, comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Iso.inv_hom_id_app_assoc]

/-- **Corepresented units compose.** Let `μ₁ : 1₁ ⟶ L₁ 1₀`, `μ₂ : 1₂ ⟶ L₂ 1₁` and
`μ : 1₂ ⟶ L 1₀` be characterized by their composites through bijections `Θ₁`, `Θ₂`, `Θ` with
morphisms out of the units, and suppose `Θ` is `Θ₂ ∘ Θ₁` through `e`. Then `μ` is the composite of
`μ₂`, `L₂ μ₁` and `leftAdjointCompIso`. -/
theorem unit_comp_leftAdjointCompIso {u₀ : C₀} {u₁ : C₁} {u₂ : C₂}
    (Θ₁ : ∀ N : C₁, (u₀ ⟶ R₁.obj N) ≃ (u₁ ⟶ N)) (Θ₂ : ∀ N : C₂, (u₁ ⟶ R₂.obj N) ≃ (u₂ ⟶ N))
    (Θ : ∀ N : C₂, (u₀ ⟶ R.obj N) ≃ (u₂ ⟶ N))
    (μ₁ : u₁ ⟶ L₁.obj u₀) (μ₂ : u₂ ⟶ L₂.obj u₁) (μ : u₂ ⟶ L.obj u₀)
    (hμ₁ : ∀ {N} (q : L₁.obj u₀ ⟶ N), μ₁ ≫ q = Θ₁ N (adj₁.homEquiv _ _ q))
    (hμ₂ : ∀ {N} (q : L₂.obj u₁ ⟶ N), μ₂ ≫ q = Θ₂ N (adj₂.homEquiv _ _ q))
    (hμ : ∀ {N} (q : L.obj u₀ ⟶ N), μ ≫ q = Θ N (adj.homEquiv _ _ q))
    (htrans : ∀ N (x : u₀ ⟶ R₁.obj (R₂.obj N)),
      Θ N (x ≫ e.hom.app N) = Θ₂ N (Θ₁ (R₂.obj N) x)) :
    μ = μ₂ ≫ L₂.map μ₁ ≫ (leftAdjointCompIso adj₁ adj₂ adj e).hom.app u₀ := by
  have h := homEquiv_eq_leftAdjointCompIso adj₁ adj₂ adj e (𝟙 (L.obj u₀))
  rw [Category.comp_id] at h
  rw [hμ₂, adj₂.homEquiv_naturality_left, hμ₁, ← htrans, ← h, ← hμ, Category.comp_id]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.RingedToposModules CategoryTheory.Sheaf

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

/-- Morphisms from `1_{O_D}` into the direct image of an `O_C`-module `N` are morphisms from
`1_{O_C}` into `N`: both are the global sections of the underlying sheaf of sets of `N`. -/
def unitPushforwardHomEquiv (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :
    (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)) ⟶
      (pushforwardModules f).obj N) ≃
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) ⟶ N) :=
  (unitTerminalHomEquiv _ _).trans
    ((f.toToposHom.pushforwardTerminalHomEquiv _).trans (unitTerminalHomEquiv _ N).symm)

/-- `unitPushforwardHomEquiv f N` sends a morphism `x` to the morphism corresponding to the image
of the global section `x` under the identification of global sections of `f_* N` with those of `N`.
-/
theorem unitPushforwardHomEquiv_apply (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))
    (x : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)) ⟶
      (pushforwardModules f).obj N) :
    unitPushforwardHomEquiv f N x = (unitTerminalHomEquiv _ N).symm
      (f.toToposHom.pushforwardTerminalHomEquiv _ (unitTerminalHomEquiv _ _ x)) :=
  rfl

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identification `1_{O_C} ≅ f^*1_{O_D}` is characterized by its composites, through
`unitPushforwardHomEquiv` and the adjunction of Stacks 03D7. -/
theorem pullbackModulesObjUnitIso_hom_comp_eq (f : RingedToposHom X Y)
    {N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))}
    (q : (f.toModulesHom.pullbackModules).obj
      (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))) ⟶ N) :
    (pullbackModulesObjUnitIso f.toModulesHom).hom ≫ q =
      unitPushforwardHomEquiv f N ((pullbackAdjPushforwardModules f).homEquiv _ _ q) := by
  have h : (pullbackAdjPushforwardModules f).homEquiv _ N q =
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom).homEquiv
        _ N q ≫ (f.toModulesPushforwardIsoApp N).hom :=
    Adjunction.homEquiv_ofNatIsoRight_apply _ _ _
  refine (pullbackModulesObjUnitIso_hom_comp f.toModulesHom N q).trans ?_
  have h' : (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))).map
      (f.toModulesPushforwardIsoApp N).hom =
        𝟙 (f.toToposHom.pushforward.obj
          (moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) N)) :=
    moduleSheafFunctor_map_ofSheafHom _ _ _
  rw [h, unitPushforwardHomEquiv_apply, unitTerminalHomEquiv_comp, h']
  exact congrArg (fun c => (unitTerminalHomEquiv _ N).symm
    (f.toToposHom.pushforwardTerminalHomEquiv _ c)) (Category.comp_id _).symm

variable [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- `unitPushforwardHomEquiv` along `h` is read in two steps along `f` and `g`, for any
comparison `π : f_* ⋙ g_* ≅ h_*` of direct images of modules which is, on underlying sheaves of
sets, a natural transformation between the direct images of the morphisms of topoi. -/
theorem unitPushforwardHomEquiv_comp (f : RingedToposHom X Y) (g : RingedToposHom Y Z)
    (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N))
    (N : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))
    (x : SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O)) ⟶
      (pushforwardModules g).obj ((pushforwardModules f).obj N)) :
    unitPushforwardHomEquiv h N (x ≫ π.hom.app N) =
      unitPushforwardHomEquiv f N (unitPushforwardHomEquiv g _ x) := by
  rw [unitPushforwardHomEquiv_apply, unitPushforwardHomEquiv_apply, unitPushforwardHomEquiv_apply,
    Equiv.apply_symm_apply, unitTerminalHomEquiv_comp, hπ]
  exact congrArg (unitTerminalHomEquiv _ N).symm
    ((MorphismOfTopoi.pushforwardTerminalHomEquiv_comp_app _ _ τ _ _).trans
      (MorphismOfTopoi.comp_pushforwardTerminalHomEquiv _ _ _ _))

/-- **The identification `1 ≅ f^*1` is compatible with composition**: for a comparison
`π : f_* ⋙ g_* ≅ h_*` of direct images of modules induced on underlying sheaves by a natural
transformation of the direct images of topoi, the identification for `h` is the one for `f`,
then `f^*` of the one for `g`, then the composition law of pullbacks adjoint to `π`. -/
theorem pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N)) :
    (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        (f.toModulesHom.pullbackModules).map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        (Adjunction.leftAdjointCompIso (pullbackAdjPushforwardModules g)
          (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules h) π).hom.app _ :=
  Adjunction.unit_comp_leftAdjointCompIso _ _ _ π (fun N => unitPushforwardHomEquiv g N)
    (fun N => unitPushforwardHomEquiv f N) (fun N => unitPushforwardHomEquiv h N) _ _ _
    (pullbackModulesObjUnitIso_hom_comp_eq g) (pullbackModulesObjUnitIso_hom_comp_eq f)
    (pullbackModulesObjUnitIso_hom_comp_eq h) (unitPushforwardHomEquiv_comp f g h π τ hπ)

/-- `pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso` for any composition law `κ` of
pullbacks equal to the one adjoint to `π`. -/
theorem pullbackModulesObjUnitIso_hom_comp_of_eq (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) (h : RingedToposHom X Z)
    (π : pushforwardModules f ⋙ pushforwardModules g ≅ pushforwardModules h)
    (τ : (g.toToposHom.comp f.toToposHom).pushforward ⟶ h.toToposHom.pushforward)
    (hπ : ∀ N, (moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      (π.hom.app N) =
      τ.app ((moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).obj N))
    (κ : g.toModulesHom.pullbackModules ⋙ f.toModulesHom.pullbackModules ≅
      h.toModulesHom.pullbackModules)
    (hκ : κ = Adjunction.leftAdjointCompIso (pullbackAdjPushforwardModules g)
          (pullbackAdjPushforwardModules f) (pullbackAdjPushforwardModules h) π) :
    (pullbackModulesObjUnitIso h.toModulesHom).hom =
      (pullbackModulesObjUnitIso f.toModulesHom).hom ≫
        (f.toModulesHom.pullbackModules).map (pullbackModulesObjUnitIso g.toModulesHom).hom ≫
        κ.hom.app _ := by
  subst hκ
  exact pullbackModulesObjUnitIso_hom_comp_leftAdjointCompIso f g h π τ hπ

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

open DCAG.Sheaves.RingedToposModules CategoryTheory.Sheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section DerivedSquare

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

end DerivedSquare

end AlgebraicGeometry.Space

end
