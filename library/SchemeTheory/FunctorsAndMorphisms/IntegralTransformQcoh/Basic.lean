/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.RepresentedBy
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.KummerTheory.Basic
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Linear functors between modules on schemes

Let `R` be a commutative ring. The sheaves of modules on a scheme over `R` form a category that is
linear over `R`.

## Main definitions

* `AlgebraicGeometry.baseRingToSections`: for a scheme `X` over `R`, the ring map from `R` to the
  functions on an open set.
* `AlgebraicGeometry.baseRingToCenter`: the action of the base ring on the category of sheaves of
  modules.
* `AlgebraicGeometry.modulesLinear`: for a scheme over `R`, the category of sheaves of modules is
  linear over `R`.

## Main results

* `AlgebraicGeometry.over_pushforward_linear`: the direct image along a morphism of schemes over `R`
  is linear over `R`.
* `AlgebraicGeometry.over_pullback_linear`: the pullback along a morphism of schemes over `R` is
  linear over `R`.
* `AlgebraicGeometry.tensorLeft_linear`: the functor `K ⊗ -` on the modules on a scheme over `R` is
  linear over `R`.
* `AlgebraicGeometry.preservesColimitsOfShape_discrete_pushforward`: the direct image of modules
  along a quasi-compact morphism preserves coproducts.

## References

* [Stacks Project, Tag 0FZB](https://stacks.math.columbia.edu/tag/0FZB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u
universe uR uC uD vC vD

namespace AlgebraicGeometry

add_to_stacks 0FZB "quasi-compactness: source criterion"
  AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_sga "3 VIB 11.1" "special case" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_sga "3 VIB 12.9" "special case" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_sga "4 VI 1.14" "(i), special case" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_sga "4 VI 1.8" "(iv), special case" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_sga "4 VI 1.9.1" "(iv), special case" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_ega "IV 1.2.4" "Case Z = Spec ℤ" AlgebraicGeometry.quasiCompact_of_compactSpace
add_to_stacks 0FZB "quasi-compactness: base change"
  AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_sga "1 VIII 3.3" "quasi-compact clause"
  AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_sga "4 VI 1.8" "(ii), special case" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_sga "4 VI 1.9.1" "(ii), special case" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_sga "4 VIII 5.1" "partial" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_sga "7 VII 1.3.8" "partial" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "I 6.3.4" "clause (iv)" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "I 6.6.4" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "III 6.9.1" "partial" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "III 6.9.4" "more general" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "III 7.7.2" "quasi-compactness of f'"
  AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "IV 1.1.2" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "IV 2.3.7" "(i)" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_ega "IV 2.6.4" "necessity in (v)" AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
add_to_stacks 0FZB "quasi-separatedness: source criterion"
  AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace
add_to_ega "IV 1.2.2" "(v), special case" AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace
add_to_ega "IV 1.2.3" AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace
add_to_ega "IV 1.2.6" "partial" AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace
add_to_stacks 0FZB "quasi-separatedness: base change"
  AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_sga "4 VI 1.8" "(ii), special case" AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_sga "4 VI 1.9.1" "(ii), special case"
  AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_sga "4 VIII 5.1" "partial" AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_sga "7 VII 1.3.8" "partial" AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_ega "IV 1.2.2" AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange
add_to_ega "IV 2.7.1" "(ii)" AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange

/-- For a scheme `X` over `R`, the ring map from `R` to the functions on an open set. -/
@[simps!]
noncomputable def baseRingToSections (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (U : X.left.Opensᵒᵖ) :
    R →+* X.left.ringCatSheaf.obj.obj U :=
  ((forget₂ CommRingCat RingCat).map
      ((Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop) ≫
    X.left.ringCatSheaf.obj.map U.unop.leTop.op).hom

/-- The multiplication by an element of the base ring, as a natural endomorphism of the sheaves of
modules. -/
@[simps!]
noncomputable def baseScalar (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (r : R) :
    CatCenter (SheafOfModules.{u} X.left.ringCatSheaf) where
  asHom := {
    app M := ⟨{
      app U := by
        letI : CommRing (X.left.ringCatSheaf.obj.obj U) :=
          inferInstanceAs (CommRing (X.left.presheaf.obj U))
        exact ModuleCat.ofHom ((baseRingToSections R X U r) •
          LinearMap.id (R := X.left.ringCatSheaf.obj.obj U) (M := M.val.obj U))
      naturality {U V} f := by
        ext x
        change baseRingToSections R X V r • (M.val.map f).hom x =
          (M.val.map f).hom (baseRingToSections R X U r • x)
        rw [M.val.map_smul]
        congr 1
        exact congrArg (fun g ↦ RingCat.Hom.hom g
          (((Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop).hom r))
          (X.left.ringCatSheaf.obj.map_comp U.unop.leTop.op f) }⟩
    naturality {M N} f := by
      change f ≫ _ = _ ≫ f
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      ext x
      exact ((f.val.app U).hom.map_smul _ x).symm }

/-- The action of the base ring on the category of sheaves of modules. -/
@[simps]
noncomputable def baseRingToCenter (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) :
    R →+* CatCenter (SheafOfModules.{u} X.left.ringCatSheaf) where
  toFun := baseScalar R X
  map_one' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U 1 • x = x
    simp
  map_mul' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U (r * s) • x =
      baseRingToSections R X U r • (baseRingToSections R X U s • x)
    simp [mul_smul]
  map_zero' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U 0 • x = 0
    simp
  map_add' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U (r + s) • x =
      baseRingToSections R X U r • x + baseRingToSections R X U s • x
    simp [add_smul]

/-- For a scheme over `R`, the category of sheaves of modules is linear over `R`. -/
@[instance_reducible]
noncomputable def modulesLinear (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) : Linear R X.left.Modules :=
  Linear.ofRingMorphism (baseRingToCenter R X)

/-- The left adjoint of a linear functor is linear. -/
lemma leftAdjoint_linear_of_rightAdjoint_linear
    {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [Preadditive C] [Preadditive D] (R : Type u) [CommRing R]
    [Linear R C] [Linear R D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [G.Linear R] : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  calc
    adj.unit.app X ≫ G.map (F.map (r • 𝟙 X)) =
        (𝟭 C).map (r • 𝟙 X) ≫ adj.unit.app X :=
          (adj.unit.naturality (r • 𝟙 X)).symm
    _ = r • adj.unit.app X := by simp
    _ = (r • adj.unit.app X) ≫ 𝟙 (G.obj (F.obj X)) := by simp
    _ = adj.unit.app X ≫ G.map (r • 𝟙 (F.obj X)) := by
          rw [Functor.map_smul, G.map_id]
          simp

/-- Equal scalars act in the same way. -/
private lemma smul_congr_left {A : Type*} [Semiring A] {N : Type*} [AddCommMonoid N]
    [Module A N] {a b : A} (h : a = b) (x : N) : a • x = b • x := by rw [h]

/-- The map on sections of a morphism over `Spec R` is compatible with the scalars from `R`. -/
private lemma app_baseRingToSections {R : Type u} [CommRing R] {X Y : Over (Spec (.of R))}
    (f : X ⟶ Y) (r : R) (U : Y.left.Opensᵒᵖ) :
    ((f.left.toRingCatSheafHom.hom.app U).hom (baseRingToSections R Y U r) :
        X.left.ringCatSheaf.obj.obj (Opposite.op (f.left ⁻¹ᵁ U.unop))) =
      baseRingToSections R X (Opposite.op (f.left ⁻¹ᵁ U.unop)) r := by
  have hY : U.unop ≤ Y.hom ⁻¹ᵁ ⊤ := le_top.trans (le_of_eq Y.hom.preimage_top.symm)
  have hX : (f.left ⁻¹ᵁ U.unop) ≤ X.hom ⁻¹ᵁ ⊤ :=
    le_top.trans (le_of_eq X.hom.preimage_top.symm)
  change (f.left.app U.unop).hom
      ((Y.hom.appLE ⊤ U.unop hY).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
    (X.hom.appLE ⊤ (f.left ⁻¹ᵁ U.unop) hX).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r)
  have heq : Y.hom.appLE ⊤ U.unop hY ≫ f.left.app U.unop =
      X.hom.appLE ⊤ (f.left ⁻¹ᵁ U.unop) hX := by
    rw [f.left.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Over.w]
  exact congrArg (fun g : CommRingCat.Hom _ _ ↦
    g.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) heq

/-- The direct image along a morphism of schemes over `R` is linear over `R`. -/
lemma over_pushforward_linear (R : Type u) [CommRing R]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) :
    letI := modulesLinear R X
    letI := modulesLinear R Y
    (Scheme.Modules.pushforward f.left).Linear R := by
  let := modulesLinear R X
  let := modulesLinear R Y
  rw [Functor.linear_iff]
  intro M r
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  exact (@smul_congr_left
    ↥(X.left.ringCatSheaf.obj.obj (Opposite.op (f.left ⁻¹ᵁ U.unop))) _ _ _ _ _ _
    (app_baseRingToSections f r U) (show M.val.obj (Opposite.op (f.left ⁻¹ᵁ U.unop)) from x)).symm

/-- The pullback along a morphism of schemes over `R` is linear over `R`. -/
lemma over_pullback_linear (R : Type u) [CommRing R]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) :
    letI := modulesLinear R X
    letI := modulesLinear R Y
    (Scheme.Modules.pullback f.left).Linear R := by
  let := modulesLinear R X
  let := modulesLinear R Y
  let : (Scheme.Modules.pushforward f.left).Linear R := over_pushforward_linear R f
  exact leftAdjoint_linear_of_rightAdjoint_linear R
    (Scheme.Modules.pullbackPushforwardAdjunction f.left)

/-- The functor `K ⊗ -` on the modules on a scheme over `R` is linear over `R`. -/
lemma tensorLeft_linear (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (K : SheafOfModules.{u} (ringSheaf X.left)) :
    letI := modulesLinear R X
    (show X.left.Modules ⥤ X.left.Modules from
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.left.presheaf, X.left.IsSheaf⟩).obj K).Linear R := by
  let := modulesLinear R X
  let ten : X.left.Modules ⥤ X.left.Modules :=
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.left.presheaf, X.left.IsSheaf⟩).obj K
  let univ := DCAG.SheafOfModules.tensorLeftFunctorUniversal X.left.presheaf
    (ringSheafCond X.left) K
  change ten.Linear R
  rw [Functor.linear_iff]
  intro M r
  apply (univ.bijective M (ten.obj M)).injective
  refine (univ.ι.naturality (r • 𝟙 M)).symm.trans ?_
  apply PresheafOfModules.hom_ext
  intro U
  let : CommRing ((ringSheaf X.left).obj.obj U) :=
    inferInstanceAs (CommRing (X.left.presheaf.obj U))
  let : Module (X.left.ringCatSheaf.obj.obj U)
      (((SheafOfModules.forget (ringSheaf X.left)).obj M).obj U) :=
    (((SheafOfModules.forget (ringSheaf X.left)).obj M).obj U).isModule
  let : Module (X.left.ringCatSheaf.obj.obj U)
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.left.presheaf, X.left.IsSheaf⟩).obj K ⋙
        SheafOfModules.forget (ringSheaf X.left)).obj M).obj U) :=
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.left.presheaf, X.left.IsSheaf⟩).obj K ⋙
      SheafOfModules.forget (ringSheaf X.left)).obj M).obj U).isModule
  exact ModuleCat.MonoidalCategory.tensor_ext fun k m ↦
    DCAG.RingedSpace.map_tmul_smul ((univ.ι.app M).app U).hom (baseRingToSections R X U r) k m

/-- If `G` is faithful and linear and `F ⋙ G` is linear, then `F` is linear. -/
lemma linear_of_faithful_comp
    {C : Type*} {D : Type*} {E : Type*}
    [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (R : Type u) [CommRing R] [Linear R C] [Linear R D] [Linear R E]
    (F : C ⥤ D) (G : D ⥤ E) [G.Faithful] [G.Linear R] [(F ⋙ G).Linear R] :
    F.Linear R := by
  constructor
  intro A B f r
  apply G.map_injective
  exact ((F ⋙ G).map_smul r f).trans (G.map_smul r (F.map f)).symm

open Opposite TopologicalSpace

/-- The sections of a sheaf of modules over `V`, as an abelian group. -/
private def sectionsAb (X : Scheme.{u}) (V : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf X.ringCatSheaf ⋙ TopCat.Sheaf.forget AddCommGrpCat X.carrier ⋙
    (evaluation (Opens X.carrier)ᵒᵖ AddCommGrpCat).obj (op V)

/-- The sections over a quasi-compact open set commute with coproducts. -/
private lemma preservesColimitsOfShape_sectionsAb (X : Scheme.{u}) {V : X.Opens}
    (hV : IsCompact (V : Set X)) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (sectionsAb X V) := by
  have := DCAG.SheafOfModules.preservesCoproducts_evaluation_of_isCompact.{u} (I := I)
    X.ringCatSheaf V hV
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    (SheafOfModules.evaluation X.ringCatSheaf (op V) ⋙
      forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op V))) AddCommGrpCat.{u}))

/-- The direct image of modules along a quasi-compact morphism preserves coproducts. -/
theorem preservesColimitsOfShape_discrete_pushforward
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (Scheme.Modules.pushforward f) := by
  refine ⟨fun {F} ↦ ?_⟩
  let τ := colimit.post F (Scheme.Modules.pushforward f)
  let T : Y.Modules ⥤ TopCat.Sheaf AddCommGrpCat Y.carrier := SheafOfModules.toSheaf Y.ringCatSheaf
  have h : IsIso (T.map τ) := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis (ι := Y.affineOpens) (B := Subtype.val)
      (by rw [Subtype.range_coe]; exact Y.isBasis_affineOpens) fun U ↦ ?_
    have := preservesColimitsOfShape_sectionsAb Y U.2.isCompact I
    have : PreservesColimitsOfShape (Discrete I)
        (Scheme.Modules.pushforward f ⋙ sectionsAb Y U) :=
      preservesColimitsOfShape_sectionsAb X (f.isCompact_preimage U.2.isCompact) I
    have hc : IsIso (colimit.post (F ⋙ Scheme.Modules.pushforward f) (sectionsAb Y U) ≫
        (sectionsAb Y U).map τ) := by
      rw [colimit.post_post]
      infer_instance
    exact IsIso.of_isIso_comp_left (colimit.post (F ⋙ Scheme.Modules.pushforward f)
      (sectionsAb Y U)) ((sectionsAb Y U).map τ)
  have : IsIso τ := (Scheme.Modules.Hom.isIso_iff_isIso_app).2 fun U ↦
    Functor.map_isIso (TopCat.Sheaf.forget AddCommGrpCat Y.carrier ⋙
      (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat).obj (op U)) (T.map τ)
  exact preservesColimit_of_isIso_post (Scheme.Modules.pushforward f) F

end AlgebraicGeometry
