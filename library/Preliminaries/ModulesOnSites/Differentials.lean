/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Differentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Representability of derivations of sheaves of rings

For a morphism `φ : O₁ ⟶ O₂` of sheaves of commutative rings on a site, the derivations of
`O₂` over `O₁` with values in a sheaf of `O₂`-modules form a covariant functor. This functor
is represented by a sheaf of modules, the sheaf of relative differentials.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.derivationsAddCommGrpFunctor` sends a sheaf of
  `O₂`-modules to the abelian group of its `O₁`-derivations.
* `AlgebraicGeometry.SheafOfModules.derivationsFunctor` is the underlying type-valued
  functor.

## Main results

* `AlgebraicGeometry.SheafOfModules.derivationsFunctor_isCorepresentable`: this functor is
  corepresentable, that is, covariantly representable.

## References

* [Stacks, Tag 04BL](https://stacks.math.columbia.edu/tag/04BL)
-/

@[expose] public section

open CategoryTheory

universe v v₁ u u₁ w₀

namespace AlgebraicGeometry.SheafOfModules

/-- The presheaf of modules with the sections `ULift (P(X))`, in a larger universe. -/
noncomputable def liftPresheaf
    {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{max u u₁ v₁ v} (R ⋙ forget₂ CommRingCat RingCat) where
  obj X := (ModuleCat.uliftFunctor.{max u u₁ v₁ v, u} (R.obj X)).obj (P.obj X)
  map {X Y} f := (ModuleCat.uliftFunctor.{max u u₁ v₁ v, u} (R.obj X)).map (P.map f)
  map_id X := by
    ext x
    exact congrArg ULift.up (P.presheaf.map_id_apply X x.down)
  map_comp f g := by
    ext x
    exact congrArg ULift.up (P.map_comp_apply f g x.down)

/-- The universal derivation of the presheaf of relative differentials, with values lifted to a
larger universe. -/
noncomputable def liftedDiffDerivation
    {C : Type u₁} [Category.{v₁} C] {S R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (φ : S ⟶ R) :
    PresheafOfModulesOfCommRing.Derivation' (liftPresheaf
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ)) φ := by
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ
  let d := PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' φ
  refine PresheafOfModulesOfCommRing.Derivation'.mk (fun X => ?_) ?_
  · exact ModuleCat.Derivation.mk (fun b => ULift.up ((d.app X).d b))
      (by intro a b; exact congrArg ULift.up ((d.app X).d_add a b))
      (by intro a b; exact congrArg ULift.up ((d.app X).d_mul a b))
      (by intro a; exact congrArg ULift.up ((d.app X).d_map a))
  · intro X Y f x
    change ULift.up (d.d (R.map f x)) = ULift.up (P.map f (d.d x))
    exact congrArg _ (d.d_map ..)

/-- Two linear maps from the lifted module of Kähler differentials are equal if they agree on the
differentials. -/
theorem liftedDiffHom_ext
    {A B : CommRingCat.{u}} (φ : A ⟶ B) {M : Type w₀}
    [AddCommGroup M] [Module B M]
    {α β : ULift.{w₀, u} (CommRingCat.KaehlerDifferential φ) →ₗ[B] M}
    (h : ∀ b : B, α (ULift.up ((CommRingCat.KaehlerDifferential.d b))) =
      β (ULift.up (CommRingCat.KaehlerDifferential.d b))) : α = β := by
  let := φ.hom.toAlgebra
  let α' : CommRingCat.KaehlerDifferential φ →ₗ[B] M :=
    α.comp ULift.moduleEquiv.symm.toLinearMap
  let β' : CommRingCat.KaehlerDifferential φ →ₗ[B] M :=
    β.comp ULift.moduleEquiv.symm.toLinearMap
  have hspan : Submodule.span B
      (Set.range (fun b : B => CommRingCat.KaehlerDifferential.d b)) = ⊤ :=
    _root_.KaehlerDifferential.span_range_derivation (↑A) (↑B)
  have hk : LinearMap.ker (α' - β') = ⊤ := by
    rw [← top_le_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    change (α' - β') (CommRingCat.KaehlerDifferential.d b) = 0
    change α (ULift.up (CommRingCat.KaehlerDifferential.d b)) -
      β (ULift.up (CommRingCat.KaehlerDifferential.d b)) = 0
    rw [h b]
    simp
  ext x
  have h0 := congrArg (fun L : CommRingCat.KaehlerDifferential φ →ₗ[B] M => L x.down)
    (LinearMap.ker_eq_top.mp hk)
  simpa [α', β'] using (sub_eq_zero.mp h0)

section Universal

variable {C : Type u₁} [Category.{v₁} C] {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)
  {M : PresheafOfModules.{max u u₁ v₁ v} (R ⋙ forget₂ CommRingCat RingCat)}

/-- The linear map from the lifted module of Kähler differentials over `X` that corresponds to a
derivation. -/
noncomputable def liftedDiffDescApp
    (d' : PresheafOfModulesOfCommRing.Derivation' M φ) (X : Cᵒᵖ) :
    (liftPresheaf.{v, v₁, u, u₁}
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ)).obj X ⟶
        M.obj X :=
  let := (φ.app X).hom.toAlgebra
  let : Module (R.obj X) (M.obj X) := (M.obj X).isModule
  let : Module (S.obj X) (M.obj X) := Module.compHom (M.obj X) (φ.app X).hom
  let : IsScalarTower (S.obj X) (R.obj X) (M.obj X) :=
    IsScalarTower.of_compHom (S.obj X) (R.obj X) (M.obj X)
  ModuleCat.ofHom (((_root_.KaehlerDifferential.linearMapEquivDerivation
    (S.obj X) (R.obj X)).symm (d'.app X)).comp
      (ULift.moduleEquiv.{u, u, max u u₁ v₁ v} (R := R.obj X)
        (M := (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          φ).obj X)).toLinearMap)

/-- The linear map of a derivation sends the differential of `b` to the value at `b`. -/
lemma liftedDiffDescApp_d (d' : PresheafOfModulesOfCommRing.Derivation' M φ) (X : Cᵒᵖ)
    (b : R.obj X) :
    (liftedDiffDescApp.{v, v₁, u, u₁} φ d' X).hom
      ((liftedDiffDerivation.{v₁, u, u₁, v} φ).d b) = d'.d b := by
  let := (φ.app X).hom.toAlgebra
  let : Module (R.obj X) (M.obj X) := (M.obj X).isModule
  let : Module (S.obj X) (M.obj X) := Module.compHom (M.obj X) (φ.app X).hom
  let : IsScalarTower (S.obj X) (R.obj X) (M.obj X) :=
    IsScalarTower.of_compHom (S.obj X) (R.obj X) (M.obj X)
  exact congrArg (fun D : (M.obj X).Derivation (φ.app X) => D.d b)
    ((_root_.KaehlerDifferential.linearMapEquivDerivation
      (S.obj X) (R.obj X) (M := M.obj X)).apply_symm_apply (d'.app X))

/-- The lifted derivation is universal among derivations into presheaves of modules in the larger
universe. -/
noncomputable def liftedDiffUniversal :
    PresheafOfModulesOfCommRing.Derivation.Universal.{max u u₁ v₁ v, u, v₁, v₁, u₁, u₁}
      (liftedDiffDerivation.{v₁, u, u₁, v} φ) := by
  let d := liftedDiffDerivation.{v₁, u, u₁, v} φ
  refine PresheafOfModulesOfCommRing.Derivation'.Universal.mk.{max u u₁ v₁ v, u, v₁, u₁}
    (fun {M} d' => { app := liftedDiffDescApp.{v, v₁, u, u₁} φ d', naturality := ?_ })
    (fun {M} d' => ?_) ?_
  · intro X Y f
    apply ModuleCat.hom_ext
    apply liftedDiffHom_ext (φ := φ.app X)
    intro b
    change (liftedDiffDescApp.{v, v₁, u, u₁} φ d' Y).hom
      ((liftPresheaf.{v, v₁, u, u₁} _).map f (d.d b)) =
        M.map f ((liftedDiffDescApp.{v, v₁, u, u₁} φ d' X).hom (d.d b))
    rw [← d.d_map, liftedDiffDescApp_d.{v, v₁, u, u₁}, d'.d_map,
      liftedDiffDescApp_d.{v, v₁, u, u₁}]
  · ext X b
    exact liftedDiffDescApp_d.{v, v₁, u, u₁} φ d' X b
  · intro M α β h
    apply PresheafOfModules.Hom.ext
    funext X
    apply ModuleCat.hom_ext
    apply liftedDiffHom_ext (φ := φ.app X)
    exact PresheafOfModulesOfCommRing.Derivation.congr_d h

end Universal

/-- The zero relative derivation. -/
def zeroDerivation {C : Type u₁} [Category.{v₁} C]
    {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)
    (M : PresheafOfModules.{v} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModulesOfCommRing.Derivation' M φ where
  d := 0
  d_mul := by simp
  d_map := by
    intros X Y f x
    simp only [AddMonoidHom.zero_apply]
    exact (M.map f).hom.map_zero.symm
  d_app := by intros; rfl

/-- The pointwise sum of relative derivations. -/
def addDerivation {C : Type u₁} [Category.{v₁} C]
    {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)
    (M : PresheafOfModules.{v} (R ⋙ forget₂ CommRingCat RingCat))
    (D E : PresheafOfModulesOfCommRing.Derivation' M φ) :
    PresheafOfModulesOfCommRing.Derivation' M φ where
  d := D.d + E.d
  d_mul := by
    intros
    simp only [AddMonoidHom.add_apply, D.d_mul, E.d_mul]
    module
  d_map := by
    intros
    simp only [AddMonoidHom.add_apply, D.d_map, E.d_map]
    exact (_root_.map_add (M.map _).hom _ _).symm
  d_app := by
    intro X a
    simp only [AddMonoidHom.add_apply]
    exact (congrArg₂ (fun x y ↦ x + y) (D.d_app a) (E.d_app a)).trans (add_zero 0)

/-- The pointwise negative of a relative derivation. -/
def negDerivation {C : Type u₁} [Category.{v₁} C]
    {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)
    (M : PresheafOfModules.{v} (R ⋙ forget₂ CommRingCat RingCat))
    (D : PresheafOfModulesOfCommRing.Derivation' M φ) :
    PresheafOfModulesOfCommRing.Derivation' M φ where
  d := -D.d
  d_mul := by
    intros
    simp only [AddMonoidHom.neg_apply, D.d_mul]
    module
  d_map := by
    intros
    simp only [AddMonoidHom.neg_apply, D.d_map]
    exact (_root_.map_neg (M.map _).hom _).symm
  d_app := by
    intro X a
    simp only [AddMonoidHom.neg_apply]
    exact (congrArg Neg.neg (D.d_app a)).trans neg_zero

/-- Relative derivations with values in a presheaf of modules form an additive commutative
group under pointwise addition. -/
instance derivationAddCommGroup {C : Type u₁} [Category.{v₁} C]
    {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ R)
    (M : PresheafOfModules.{v} (R ⋙ forget₂ CommRingCat RingCat)) :
    AddCommGroup (PresheafOfModulesOfCommRing.Derivation' M φ) := by
  letI : Zero (PresheafOfModulesOfCommRing.Derivation' M φ) := ⟨zeroDerivation φ M⟩
  letI : Add (PresheafOfModulesOfCommRing.Derivation' M φ) := ⟨addDerivation φ M⟩
  letI : Neg (PresheafOfModulesOfCommRing.Derivation' M φ) := ⟨negDerivation φ M⟩
  exact
    { nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc D E G := by ext X x; exact add_assoc _ _ _
      zero_add D := by ext X x; exact zero_add _
      add_zero D := by ext X x; exact add_zero _
      neg_add_cancel D := by ext X x; exact neg_add_cancel _
      add_comm D E := by ext X x; exact add_comm _ _ }

/-- Derivations with values in a sheaf of modules over
`DCAG.SheafOfModules.Tensor.ringSheaf O₂` form an additive commutative group. -/
instance derivationAddCommGroupSheaf {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {O₁ O₂ : Sheaf J CommRingCat.{u}} (φ : O₁ ⟶ O₂)
    (F : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf O₂)) :
    AddCommGroup (PresheafOfModulesOfCommRing.Derivation' F.val φ.hom) :=
  derivationAddCommGroup (M := F.val) φ.hom

/-- The covariant functor taking an `O₂`-module sheaf to the abelian group of derivations of
`O₂` over `O₁` with values in that module. Its action on morphisms is postcomposition. -/
@[ega "0 20.2.1" "Clause 20.2.1.1"]
noncomputable def derivationsAddCommGrpFunctor {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (O₁ O₂ : Sheaf J CommRingCat.{u}) (φ : O₁ ⟶ O₂) :
    _root_.SheafOfModules.{max u u₁ v₁ v} (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ⥤
      AddCommGrpCat.{max u u₁ v₁ v} where
  obj F := AddCommGrpCat.of (PresheafOfModulesOfCommRing.Derivation' F.val φ.hom)
  map {X Y} f := AddCommGrpCat.ofHom
    { toFun := fun D ↦ D.postcomp f.val
      map_zero' := by ext U x; exact (f.val.app U).hom.map_zero
      map_add' := by intros; ext U x; exact (f.val.app U).hom.map_add _ _ }
  map_id F := by
    apply AddCommGrpCat.hom_ext
    ext D U x
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    ext D U x
    rfl

/-- The underlying type-valued functor of `derivationsAddCommGrpFunctor`. -/
noncomputable abbrev derivationsFunctor {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (O₁ O₂ : Sheaf J CommRingCat.{u}) (φ : O₁ ⟶ O₂) :=
  derivationsAddCommGrpFunctor.{v} O₁ O₂ φ ⋙ forget AddCommGrpCat

universe w

/-- On an essentially small site, sheafification inverts exactly the locally bijective maps. -/
theorem siteWEqualsLocallyBijective {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} [EssentiallySmall.{w} C] :
    J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v₁, _, u₁, _, w} J

/-- A derivation through which every derivation factors uniquely corepresents the derivations
functor. -/
noncomputable def universalDerivationCorepresentableBy
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (O₁ O₂ : Sheaf J CommRingCat.{u}) (φ : O₁ ⟶ O₂)
    {Ω : _root_.SheafOfModules.{max u u₁ v₁ v} (DCAG.SheafOfModules.Tensor.ringSheaf O₂)}
    (d : PresheafOfModulesOfCommRing.Derivation' Ω.val φ.hom)
    (h : ∀ (F : _root_.SheafOfModules.{max u u₁ v₁ v} (DCAG.SheafOfModules.Tensor.ringSheaf O₂))
      (D : PresheafOfModulesOfCommRing.Derivation' F.val φ.hom),
        ∃! f : Ω ⟶ F, d.postcomp f.val = D) :
    (derivationsFunctor.{v} O₁ O₂ φ).CorepresentableBy Ω := by
  refine { homEquiv := ?_, homEquiv_comp := ?_ }
  · intro F
    refine ⟨fun f ↦ d.postcomp f.val, fun D ↦ Classical.choose (h F D), ?_, ?_⟩
    · intro f
      exact ((Classical.choose_spec (h F (d.postcomp f.val))).2 f rfl).symm
    · intro D
      exact (Classical.choose_spec (h F D)).1
  · intro F G g f
    change d.postcomp (f.val ≫ g.val) = (d.postcomp f.val).postcomp g.val
    ext X x
    rfl

/-- A universal derivation into a presheaf of modules, followed by the unit of sheafification, is
universal among the derivations into sheaves of modules. -/
private lemma existsUnique_postcomp_sheafification {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    {O₁ O₂ : Sheaf J CommRingCat.{u}} {φ : O₁ ⟶ O₂}
    {Q : PresheafOfModules.{v} (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj}
    {d : PresheafOfModulesOfCommRing.Derivation' Q φ.hom} (hd : d.Universal)
    (F : _root_.SheafOfModules.{v} (DCAG.SheafOfModules.Tensor.ringSheaf O₂))
    (D : PresheafOfModulesOfCommRing.Derivation' F.val φ.hom) :
    ∃! f : (PresheafOfModules.sheafification
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)).obj Q ⟶ F,
      (d.postcomp ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)).unit.app Q)).postcomp f.val = D := by
  let e := PresheafOfModules.sheafificationHomEquiv (F := F) (P := Q)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)
  have hmap (f) : (d.postcomp ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)).unit.app Q)).postcomp f.val =
        d.postcomp (e f) := by
    ext X x
    rfl
  refine ⟨e.symm (hd.desc D), ?_, fun f hf => e.injective ?_⟩
  · dsimp only
    rw [hmap]
    exact (congrArg d.postcomp (e.apply_symm_apply _)).trans (hd.fac D)
  · refine Eq.trans ?_ (e.apply_symm_apply _).symm
    exact hd.postcomp_injective _ _ (((hmap f).symm.trans hf).trans (hd.fac D).symm)

/-- For a homomorphism of sheaves of commutative rings, the functor
sending a sheaf of modules to the type of relative derivations is represented by a sheaf
of modules. -/
@[stacks 04BL]
instance derivationsFunctor_isCorepresentable {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (O₁ O₂ : Sheaf J CommRingCat.{u}) (φ : O₁ ⟶ O₂) :
    (derivationsFunctor.{v} O₁ O₂ φ).IsCorepresentable := by
  let : EssentiallySmall.{max u u₁ v₁ v} C := inferInstance
  let : HasSheafify J AddCommGrpCat.{max u u₁ v₁ v} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{max u u₁ v₁ v} :=
    siteWEqualsLocallyBijective (J := J)
  exact (universalDerivationCorepresentableBy O₁ O₂ φ _
    (existsUnique_postcomp_sheafification
      (liftedDiffUniversal.{v, v₁, u, u₁} φ.hom))).isCorepresentable

end AlgebraicGeometry.SheafOfModules
