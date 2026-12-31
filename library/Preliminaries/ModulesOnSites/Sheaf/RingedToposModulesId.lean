/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModulesId.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardCompMonoidal
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId

/-!
# The direct image of modules along the identity of a ringed topos
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf

universe w v u

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.Sheaves.RingedToposModules

section Identity

variable (X : RingedTopos.{v, u, w})
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]

/-- The identity morphism of a ringed topos. -/
protected def RingedToposHom.id : RingedToposHom X X :=
  (AlgebraicGeometry.RingedToposHom.id X).toModulesHom

/-- The direct image along the identity is the identity. -/
@[simp]
theorem RingedToposHom.id_toToposHom_pushforward :
    (RingedToposHom.id X).toToposHom.pushforward = 𝟭 X.Topos :=
  rfl

/-- The inverse image along the identity is the identity. -/
@[simp]
theorem RingedToposHom.id_toToposHom_inverseImage :
    (RingedToposHom.id X).toToposHom.inverseImage = 𝟭 X.Topos :=
  rfl

end Identity

section Comparison

variable {X : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (f : RingedToposHom X X)
  (M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- The morphism `f_* M ⟶ M` of sheaves of sets of `σ : f_* ⟶ 𝟭`. -/
abbrev pushforwardIdComparisonSheafHom (σ : f.toToposHom.pushforward ⟶ 𝟭 X.Topos) :
    Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ((pushforwardModules f).obj M) ⟶
      Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M :=
  σ.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)

/-- The morphism `M ⟶ f_* M` of sheaves of sets of `σ : 𝟭 ⟶ f_*`. -/
abbrev pushforwardIdComparisonSheafHomSymm (σ : 𝟭 X.Topos ⟶ f.toToposHom.pushforward) :
    Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M ⟶
      Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((pushforwardModules f).obj M) :=
  σ.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)

/-- The morphism `f_* M ⟶ M` of `σ` is additive. -/
lemma sectionsFunctor_map_pushforwardIdComparison_add (V : X.Cᵒᵖ)
    (σ : f.toToposHom.pushforward ⟶ 𝟭 X.Topos)
    (x y : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((pushforwardModules f).obj M))) :
    (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHom f M σ) (x + y) =
      (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHom f M σ) x +
        (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHom f M σ) y := by
  have hnat := Sheaf.moduleAddObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
    (Functor.whiskerRight σ (Sheaf.sectionsFunctor X.J V)) x y
  rw [pushforwardModules_add f M V x y]
  exact hnat.trans (Sheaf.sectionsFunctor_map_moduleAddHom
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (G := M) V _ _)

/-- The morphism `f_* M ⟶ M` of `σ` is linear if `σ` takes `f♯` to the identity. -/
lemma sectionsFunctor_map_pushforwardIdComparison_smul (V : X.Cᵒᵖ)
    (σ : f.toToposHom.pushforward ⟶ 𝟭 X.Topos)
    (hσ : fSharpSet f ≫ σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) =
      𝟙 _)
    (r : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (x : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        ((pushforwardModules f).obj M))) :
    (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHom f M σ) (r • x) =
      r • (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHom f M σ) x := by
  have hnat := Sheaf.moduleSMulObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
    (Functor.whiskerRight σ (Sheaf.sectionsFunctor X.J V))
    ((Sheaf.sectionsFunctor X.J V).map (fSharpSet f) r) x
  have hscal : (Sheaf.sectionsFunctor X.J V).map
        (σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
        ((Sheaf.sectionsFunctor X.J V).map (fSharpSet f) r) = r :=
    ((Sheaf.sectionsFunctor X.J V).map_comp_apply (fSharpSet f)
        (σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) r).symm.trans
      ((congrArg (fun m ↦ (Sheaf.sectionsFunctor X.J V).map m r) hσ).trans
        ((Sheaf.sectionsFunctor X.J V).map_id_apply _ r))
  rw [pushforwardModules_smul_fSharpSet f M V r x]
  refine hnat.trans ?_
  rw [Functor.whiskerRight_app, hscal]
  exact Sheaf.sectionsFunctor_map_moduleSMulHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
    (G := M) V _ _

/-- The morphism `M ⟶ f_* M` of `σ` is additive. -/
lemma sectionsFunctor_map_pushforwardIdComparisonSymm_add (V : X.Cᵒᵖ)
    (σ : 𝟭 X.Topos ⟶ f.toToposHom.pushforward)
    (x y : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)) :
    (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ) (x + y) =
      (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ) x +
        (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ) y := by
  have hnat := Sheaf.moduleAddObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
    (Functor.whiskerRight σ (Sheaf.sectionsFunctor X.J V)) x y
  rw [pushforwardModules_add f M V]
  exact (congrArg ((Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ))
    (Sheaf.sectionsFunctor_map_moduleAddHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (G := M) V x y).symm).trans hnat

/-- The morphism `M ⟶ f_* M` of `σ` is linear if `σ` takes the identity to `f♯`. -/
lemma sectionsFunctor_map_pushforwardIdComparisonSymm_smul (V : X.Cᵒᵖ)
    (σ : 𝟭 X.Topos ⟶ f.toToposHom.pushforward)
    (hσ : σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = fSharpSet f)
    (r : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (x : (Sheaf.sectionsFunctor X.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)) :
    (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ) (r • x) =
      r • (Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ) x := by
  have hnat := Sheaf.moduleSMulObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
    (Functor.whiskerRight σ (Sheaf.sectionsFunctor X.J V)) r x
  rw [pushforwardModules_smul_fSharpSet f M V, ← hσ]
  exact (congrArg ((Sheaf.sectionsFunctor X.J V).map (pushforwardIdComparisonSheafHomSymm f M σ))
    (Sheaf.sectionsFunctor_map_moduleSMulHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (G := M) V r x).symm).trans hnat

variable (τ : f.toToposHom.pushforward ≅ 𝟭 X.Topos)
  (hτ : fSharpSet f ≫
    τ.hom.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = 𝟙 _)

omit [X.J.HasSheafCompose (forget AddCommGrpCat)] in
include hτ in
/-- The inverse of `τ` takes the identity to `f♯`. -/
theorem inv_app_ringSheaf_eq_fSharpSet :
    τ.inv.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = fSharpSet f :=
  ((Iso.comp_hom_eq_id
    (τ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))).1 hτ).symm

/-- The isomorphism `f_* M ≅ M` of `τ : f_* ≅ 𝟭`. -/
def pushforwardModulesIsoOfComparisonApp :
    (pushforwardModules f).obj M ≅ M where
  hom := ofSheafHom (pushforwardIdComparisonSheafHom f M τ.hom)
    (fun V ↦ sectionsFunctor_map_pushforwardIdComparison_add f M V τ.hom)
    (fun V ↦ sectionsFunctor_map_pushforwardIdComparison_smul f M V τ.hom hτ)
  inv := ofSheafHom (pushforwardIdComparisonSheafHomSymm f M τ.inv)
    (fun V ↦ sectionsFunctor_map_pushforwardIdComparisonSymm_add f M V τ.inv)
    (fun V ↦ sectionsFunctor_map_pushforwardIdComparisonSymm_smul f M V τ.inv
      (inv_app_ringSheaf_eq_fSharpSet f τ hτ))
  hom_inv_id := hom_ext_moduleSheafFunctor (by
    rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ofSheafHom,
      moduleSheafFunctor_map_ofSheafHom, CategoryTheory.Functor.map_id]
    exact τ.hom_inv_id_app _)
  inv_hom_id := hom_ext_moduleSheafFunctor (by
    rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ofSheafHom,
      moduleSheafFunctor_map_ofSheafHom, CategoryTheory.Functor.map_id]
    exact τ.inv_hom_id_app _)

variable {M}

/-- If `τ : f_* ≅ 𝟭` on sheaves of sets takes `f♯` to the identity, then `f_* ≅ 𝟭` on sheaves of
modules. -/
def pushforwardModulesIsoOfComparison :
    pushforwardModules f ≅
      𝟭 (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  NatIso.ofComponents (fun M ↦ pushforwardModulesIsoOfComparisonApp f M τ hτ)
    (fun {M N} α ↦ hom_ext_moduleSheafFunctor (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      exact (congrArg (· ≫ _) (moduleSheafFunctor_map_pushforwardModules_map f α)).trans
        (τ.hom.naturality
          ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map α))))

/-- `pushforwardModulesIsoOfComparison` is `τ` on the sheaves of sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesIsoOfComparison_hom_app
    (M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
        ((pushforwardModulesIsoOfComparison f τ hτ).hom.app M) =
      pushforwardIdComparisonSheafHom f M τ.hom :=
  rfl

end Comparison

section Generic

variable {C : Type*} [Category C]

/-- An equation of three morphisms followed by a fourth. -/
theorem comp_comp_comp_of_eq {P Q R S T : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {e : P ⟶ S}
    (h : a ≫ b ≫ c = e) (d : S ⟶ T) : a ≫ b ≫ c ≫ d = e ≫ d := by
  rw [← h]
  simp only [Category.assoc]

end Generic

section Monoidal

variable {X : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X X) (τ : f.toToposHom.pushforward ≅ 𝟭 X.Topos)
  (hτ : fSharpSet f ≫
    τ.hom.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = 𝟙 _)

/-- The structure morphism of `f_*` followed by `f_* ≅ 𝟭`, on the pairings. -/
theorem prodComparison_comp_tensorPairing_comp_μ_comp_pushforwardModulesIsoOfComparison
    (M N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    prodComparison f.toToposHom.pushforward
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) ≫
      tensorPairing ((pushforwardModules f).obj M) ((pushforwardModules f).obj N) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
          (Functor.LaxMonoidal.μ (pushforwardModules f) M N ≫
            (pushforwardModulesIsoOfComparison f τ hτ).hom.app (M ⊗ N)) =
      τ.hom.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M ⨯
          Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) ≫
        tensorPairing M N := by
  rw [CategoryTheory.Functor.map_comp,
    moduleSheafFunctor_map_pushforwardModulesIsoOfComparison_hom_app]
  exact (comp_comp_comp_of_eq (prodComparison_comp_tensorPairing_comp_μ f M N) _).trans
    (τ.hom.naturality (tensorPairing M N))

/-- The tensor product of two isomorphisms `f_* M ≅ M`, on the pairings. -/
theorem prodComparison_comp_tensorPairing_comp_pushforwardModulesIsoOfComparison_tensorHom
    (M N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    prodComparison f.toToposHom.pushforward
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) ≫
      tensorPairing ((pushforwardModules f).obj M) ((pushforwardModules f).obj N) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
          ((pushforwardModulesIsoOfComparison f τ hτ).hom.app M ⊗ₘ
            (pushforwardModulesIsoOfComparison f τ hτ).hom.app N) =
      τ.hom.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M ⨯
          Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) ≫
        tensorPairing M N := by
  have h₂ := tensorPairing_comp_tensorHom ((pushforwardModulesIsoOfComparison f τ hτ).hom.app M)
    ((pushforwardModulesIsoOfComparison f τ hτ).hom.app N)
  exact (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ tensorPairing M N) ((prodComparison_natural_of_natTrans τ.hom).symm.trans
      ((congrArg (_ ≫ ·) (prod.lift_fst_snd)).trans (Category.comp_id _)))))

/-- The isomorphism `f_* ≅ 𝟭` respects the structure morphisms of tensor products. -/
theorem pushforwardModulesIsoOfComparison_μ
    (M N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    Functor.LaxMonoidal.μ (pushforwardModules f) M N ≫
        (pushforwardModulesIsoOfComparison f τ hτ).hom.app (M ⊗ N) =
      (pushforwardModulesIsoOfComparison f τ hτ).hom.app M ⊗ₘ
        (pushforwardModulesIsoOfComparison f τ hτ).hom.app N := by
  have := f.toToposHom.adj.rightAdjoint_preservesLimits
  refine hom_ext_tensorPairing ((cancel_epi (prodComparison f.toToposHom.pushforward
    (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)
    (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N))).1 ?_)
  exact (prodComparison_comp_tensorPairing_comp_μ_comp_pushforwardModulesIsoOfComparison f τ hτ
    M N).trans
      (prodComparison_comp_tensorPairing_comp_pushforwardModulesIsoOfComparison_tensorHom f τ hτ
        M N).symm

/-- The isomorphism `f_* ≅ 𝟭` respects the structure morphisms of the units. -/
theorem pushforwardModulesIsoOfComparison_ε :
    Functor.LaxMonoidal.ε (pushforwardModules f) ≫
        (pushforwardModulesIsoOfComparison f τ hτ).hom.app
          (𝟙_ (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) = 𝟙 _ := by
  refine hom_ext_moduleSheafFunctor ?_
  rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ε,
    moduleSheafFunctor_map_pushforwardModulesIsoOfComparison_hom_app,
    CategoryTheory.Functor.map_id]
  exact hτ

/-- The isomorphism `f_* ≅ 𝟭` is monoidal. -/
instance isMonoidal_pushforwardModulesIsoOfComparison_hom :
    NatTrans.IsMonoidal (pushforwardModulesIsoOfComparison f τ hτ).hom where
  unit := (pushforwardModulesIsoOfComparison_ε f τ hτ).trans (Category.id_comp _).symm
  tensor M N := (pushforwardModulesIsoOfComparison_μ f τ hτ M N).trans (Category.comp_id _).symm

end Monoidal

/-! ### The identity morphism -/

section IdentityPushforward

variable (X : RingedTopos.{v, u, w})
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The direct image of sheaves of sets along the identity is the identity. -/
abbrev idToposPushforwardIso : (RingedToposHom.id X).toToposHom.pushforward ≅ 𝟭 X.Topos :=
  Iso.refl _

omit [X.J.HasSheafCompose (forget AddCommGrpCat)] in
/-- `idToposPushforwardIso` takes the structure morphism to the identity. -/
theorem fSharpSet_id_comp_idToposPushforwardIso :
    fSharpSet (RingedToposHom.id X) ≫
        (idToposPushforwardIso X).hom.app
          (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = 𝟙 _ :=
  Category.comp_id _

/-- The direct image of sheaves of modules along the identity is the identity. -/
def pushforwardModulesIdIso :
    pushforwardModules (RingedToposHom.id X) ≅
      𝟭 (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  pushforwardModulesIsoOfComparison (RingedToposHom.id X) (idToposPushforwardIso X)
    (fSharpSet_id_comp_idToposPushforwardIso X)

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The isomorphism `id_* ≅ 𝟭` is monoidal. -/
instance isMonoidal_pushforwardModulesIdIso_hom :
    NatTrans.IsMonoidal (pushforwardModulesIdIso X).hom :=
  isMonoidal_pushforwardModulesIsoOfComparison_hom _ _ _

end IdentityPushforward

end DCAG.Sheaves.RingedToposModules
