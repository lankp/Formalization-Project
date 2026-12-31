/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorDualEndomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Rank-one endomorphisms, `F ⊗ F^∨ ≅ SheafHom(F, F)`, and the canonical coevaluation

## Main definitions

* `DCAG.SheafOfModules.restrSections`: the section of `F|_U` on the slice site `C/U` determined by a
  section `f` of `F` over `U`: its value at an object `V` of `C/U` is the restriction of `f`.
* `DCAG.SheafOfModules.mulRestrSection`: multiplication by a section: the `𝒪|_U`-linear map `𝒪|_U ⟶
  F|_U` sending a section `c` of the structure sheaf to `c • f|_U`.
* `DCAG.SheafOfModules.rankOneSection`: the rank-one endomorphism `g ↦ lam(g) • f` of `F|_U`, as a
  section of `SheafHom(F, F)` over `U`.
* `DCAG.SheafOfModules.endPresheaf`: the rank-one map `F ⊗ F^∨ ⟶ SheafHom(F, F)`, as a morphism out
  of the pointwise tensor product of presheaves of modules.
* `DCAG.SheafOfModules.endEval`: the value of a section of `SheafHom(F, F)` over `U` on a section of
  `F` over `U`.
* `DCAG.SheafOfModules.FiniteDualBasis`: a finite dual basis for `F` over an object `U` of the site.
* `DCAG.SheafOfModules.FiniteDualBasis.restrict`: a finite dual basis restricts along any morphism
  of the site: being a summand of a finite free sheaf of modules is stable under restriction.
* `DCAG.SheafOfModules.identitySections`: the global section of `SheafHom(F, F)` whose value over
  every object is the identity.
* `DCAG.SheafOfModules.identityEndomorphism`: the identity endomorphism as a global section of
  `SheafHom(F, F)`: the morphism `𝒪 ⟶ SheafHom(F, F)` whose value on every object is the identity of
  the restricted sheaf.
* `DCAG.SheafOfModules.tensorDualToEndomorphism`: the canonical rank-one morphism `F ⊗ F^∨ ⟶
  SheafHom(F, F)` of sheaves of modules.
* `DCAG.SheafOfModules.toTensorSheafSection`: a local pure tensor, viewed in the tensor product
  sheaf through the sheafification unit.
* `DCAG.SheafOfModules.coevaluation`: the coevaluation `𝒪 ⟶ F ⊗ F^∨` of a sheaf of modules which is
  locally a direct summand of a finite free one: the inverse image of the identity under `F ⊗ F^∨ ≅
  SheafHom(F, F)`.

## Main results

* `DCAG.SheafOfModules.restrSections_eval`: the value of `restrSections f` at an object `V` of `C/U`
  is the restriction of `f` to `V`.
* `DCAG.SheafOfModules.rankOneSection_app`: the defining formula for the rank-one operator, read off
  at an object `V` of the slice site `C/U`: it sends a section `g` of `F` over `V.left` to `lam(g) •
  f|_V`.
* `DCAG.SheafOfModules.dualApp_add`: sections of the dual are added componentwise.
* `DCAG.SheafOfModules.dualApp_smul_left`: the structure sheaf acts on the dual componentwise,
  through restriction of the scalar.
* `DCAG.SheafOfModules.resSection_add`: restriction is additive on sections.
* `DCAG.SheafOfModules.resSection_smul`: restriction is homogeneous on sections, through restriction
  of the scalar.
* `DCAG.SheafOfModules.internalHom_ext`: two sections of `SheafHom(F, G)` over `U` with the same
  components agree.
* `DCAG.SheafOfModules.fRestr_eq_resRing`: the restriction of a scalar used by the module structure
  of `SheafHom(F, G)` is the restriction map of the structure sheaf.
* `DCAG.SheafOfModules.rankOneSection_add_left`: the rank-one operator is additive in the section.
* `DCAG.SheafOfModules.smul_comm_section`: two restricted scalars commute in their action on a
  section, because the structure sheaf is a sheaf of commutative rings.
* `DCAG.SheafOfModules.rankOneSection_smul_left`: the rank-one operator is homogeneous in the
  section.
* `DCAG.SheafOfModules.rankOneSection_add_right`: the rank-one operator is additive in the
  functional.
* `DCAG.SheafOfModules.rankOneSection_smul_right`: the rank-one operator is homogeneous in the
  functional.
* `DCAG.SheafOfModules.rankOneSection_naturality`: the rank-one operator is natural: restricting the
  section and the functional from `X` to `Y` and then forming the rank-one operator is restricting
  the rank-one operator.
* `DCAG.SheafOfModules.endPresheaf_tmul`: the rank-one map sends the pure tensor `f ⊗ lam` to the
  rank-one operator `g ↦ lam(g) • f`.
* `DCAG.SheafOfModules.endEval_add`: evaluation of sections of `SheafHom(F, F)` is additive in the
  endomorphism.
* `DCAG.SheafOfModules.FiniteDualBasis.coord_smul`: `span` read off at the terminal object of `C/U`:
  a section of `F` over `U` is the combination of the basis sections with its own coordinates.
* `DCAG.SheafOfModules.FiniteDualBasis.eq_sum_smul_lam`: a finite dual basis reproduces every
  section of the dual.
* `DCAG.SheafOfModules.bijective_endPresheaf_app_of_finiteDualBasis`: a finite dual basis makes the
  rank-one map bijective on sections over `U`.
* `DCAG.SheafOfModules.isLocallyInjective_endPresheaf`: the rank-one map is locally injective when
  `F` has finite dual bases on a family covering the final object.
* `DCAG.SheafOfModules.isLocallySurjective_endPresheaf`: the rank-one map is locally surjective when
  `F` has finite dual bases on a family covering the final object.
* `DCAG.SheafOfModules.identityEndomorphism_app_one`: the value of the identity endomorphism at the
  unit section over `U` is the identity of `F|_U`.
* `DCAG.SheafOfModules.unit_comp_tensorDualToEndomorphism_val`: the canonical morphism `F ⊗ F^∨ ⟶
  SheafHom(F, F)` composed with the sheafification unit is `DCAG.SheafOfModules.endPresheaf`.
* `DCAG.SheafOfModules.tensorDualToEndomorphism_toTensorSheafSection`: the canonical morphism on a
  local pure tensor is the rank-one operator.
* `DCAG.SheafOfModules.isIso_sheafify_map_endPresheaf`: sheafification inverts the rank-one map,
  when `F` has finite dual bases on a family covering the final object.
* `DCAG.SheafOfModules.isIso_tensorDualToEndomorphism`: `F ⊗ F^∨ ⟶ SheafHom(F, F)` is an isomorphism
  when `F` has finite dual bases on a family covering the final object — that is, when `F` is
  locally a direct summand of a finite free sheaf of modules.
* `DCAG.SheafOfModules.coevaluation_comp_tensorDualToEndomorphism`: Coevaluation composed with the
  rank-one isomorphism is the identity endomorphism.
* `DCAG.SheafOfModules.coevaluation_app_one_eq_sum_of_dualBasis`: the local formula for the
  canonical coevaluation.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FNY](https://stacks.math.columbia.edu/tag/0FNY)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0FNZ](https://stacks.math.columbia.edu/tag/0FNZ)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite

universe v u

namespace DCAG.SheafOfModules

section RankOne

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  {F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

attribute [local instance] commRingStructureSheafObj moduleStructureSheafObj

/-- The section of `F|_U` on the slice site `C/U` determined by a section `f` of `F` over `U`: its
value at an object `V` of `C/U` is the restriction of `f`. -/
noncomputable def restrSections {U : C} (f : F.val.obj (op U)) :
    ((restrFun 𝒪 U).obj F.val).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ resSection V f) (by
    intro V W k
    change (F.val.map k.unop.left.op).hom ((F.val.map V.unop.hom.op).hom f) = resSection W f
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w k.unop]
    rfl)

/-- The value of `restrSections f` at an object `V` of `C/U` is the restriction of `f` to `V`. -/
@[simp]
lemma restrSections_eval {U : C} (f : F.val.obj (op U)) (V : (Over U)ᵒᵖ) :
    (restrSections 𝒪 h𝒪 f).eval V = resSection V f := rfl

/-- Multiplication by a section: the `𝒪|_U`-linear map `𝒪|_U ⟶ F|_U` sending a section `c` of the
structure sheaf to `c • f|_U`. -/
noncomputable def mulRestrSection {U : C} (f : F.val.obj (op U)) :
    (restrFun 𝒪 U).obj (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val ⟶
      (restrFun 𝒪 U).obj F.val :=
  ((restrFun 𝒪 U).obj F.val).unitHomEquiv.symm (restrSections 𝒪 h𝒪 f)

/-- The rank-one endomorphism `g ↦ lam(g) • f` of `F|_U`, as a section of `SheafHom(F, F)` over `U`.
-/
noncomputable def rankOneSection {U : C} (f : F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    (sheafHom 𝒪 h𝒪 F F).val.obj (op U) :=
  lam ≫ mulRestrSection 𝒪 h𝒪 f

/-- The defining formula for the rank-one operator, read off at an object `V` of the slice site
`C/U`: it sends a section `g` of `F` over `V.left` to `lam(g) • f|_V`. -/
lemma rankOneSection_app {U : C} (f : F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : F.val.obj (op V.unop.left)) :
    ((rankOneSection 𝒪 h𝒪 f lam).app V).hom g = dualApp lam V g • resSection V f := rfl

/-- Sections of the dual are added componentwise. -/
lemma dualApp_add {U : C} (lam mu : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : F.val.obj (op V.unop.left)) :
    dualApp (lam + mu) V g = dualApp lam V g + dualApp mu V g := rfl

/-- The structure sheaf acts on the dual componentwise, through restriction of the scalar. -/
lemma dualApp_smul_left {U : C} (a : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪).obj.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : F.val.obj (op V.unop.left)) :
    dualApp (a • lam) V g = resRing V a * dualApp lam V g := rfl

/-- Restriction is additive on sections. -/
lemma resSection_add {U : C} (x y : F.val.obj (op U)) (V : (Over U)ᵒᵖ) :
    resSection (L := F) V (x + y) = resSection V x + resSection V y :=
  map_add (F.val.map V.unop.hom.op).hom x y

/-- Restriction is homogeneous on sections, through restriction of the scalar. -/
lemma resSection_smul {U : C} (a : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪).obj.obj (op U))
    (x : F.val.obj (op U)) (V : (Over U)ᵒᵖ) :
    resSection (L := F) V (a • x) = resRing V a • resSection V x :=
  PresheafOfModules.map_smul F.val V.unop.hom.op a x

/-- Two sections of `SheafHom(F, G)` over `U` with the same components agree. -/
lemma internalHom_ext {U : C} {G : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (α β : (sheafHom 𝒪 h𝒪 F G).val.obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      (α.app V).hom g = (β.app V).hom g) : α = β :=
  PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext (h V))

/-- Sections of `SheafHom(F, G)` are added componentwise. -/
lemma internalHom_add_app_apply {U : C}
    {G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (α β : (sheafHom 𝒪 h𝒪 F G).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : F.val.obj (op V.unop.left)) :
    ((α + β).app V).hom g = (α.app V).hom g + (β.app V).hom g := rfl

/-- The restriction of a scalar used by the module structure of `SheafHom(F, G)` is the restriction
map of the structure sheaf. -/
lemma fRestr_eq_resRing {U : C} (a : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪).obj.obj (op U))
    (V : (Over U)ᵒᵖ) : fRestr 𝒪 U a V = resRing (𝒪 := 𝒪) (h𝒪 := h𝒪) V a := rfl

/-- The rank-one operator is additive in the section. -/
lemma rankOneSection_add_left {U : C} (f f' : F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    rankOneSection 𝒪 h𝒪 (f + f') lam =
      rankOneSection 𝒪 h𝒪 f lam + rankOneSection 𝒪 h𝒪 f' lam :=
  internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦
    (rankOneSection_app 𝒪 h𝒪 (f + f') lam V g).trans
      (((congrArg (dualApp lam V g • ·) (resSection_add 𝒪 h𝒪 f f' V)).trans
        (smul_add (dualApp lam V g) (resSection V f) (resSection V f'))).trans
      ((internalHom_add_app_apply 𝒪 h𝒪 (rankOneSection 𝒪 h𝒪 f lam)
        (rankOneSection 𝒪 h𝒪 f' lam) V g).symm))

/-- Two restricted scalars commute in their action on a section, because the structure sheaf is a
sheaf of commutative rings. -/
lemma smul_comm_section {U : C} (V : (Over U)ᵒᵖ)
    (c d : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op
      V.unop.left))
    (x : F.val.obj (op V.unop.left)) : c • d • x = d • c • x := by
  rw [smul_smul, smul_smul, mul_comm]

/-- The rank-one operator is homogeneous in the section. -/
lemma rankOneSection_smul_left {U : C}
    (a : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) (f :
      F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    rankOneSection 𝒪 h𝒪 (a • f) lam = a • rankOneSection 𝒪 h𝒪 f lam := by
  refine internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦ ?_
  refine Eq.trans ?_ (internalHom_smul_app_apply 𝒪 F.val F.val U a
    (rankOneSection 𝒪 h𝒪 f lam) V g).symm
  rw [fRestr_eq_resRing, rankOneSection_app, rankOneSection_app, resSection_smul]
  exact smul_comm_section 𝒪 h𝒪 V _ _ _

/-- The rank-one operator is additive in the functional. -/
lemma rankOneSection_add_right {U : C} (f : F.val.obj (op U))
    (lam mu : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    rankOneSection 𝒪 h𝒪 f (lam + mu) =
      rankOneSection 𝒪 h𝒪 f lam + rankOneSection 𝒪 h𝒪 f mu :=
  internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦
    (rankOneSection_app 𝒪 h𝒪 f (lam + mu) V g).trans
      (((congrArg (· • resSection V f) (dualApp_add 𝒪 h𝒪 lam mu V g)).trans
        (add_smul (dualApp lam V g) (dualApp mu V g) (resSection V f))).trans
      ((internalHom_add_app_apply 𝒪 h𝒪 (rankOneSection 𝒪 h𝒪 f lam)
        (rankOneSection 𝒪 h𝒪 f mu) V g).symm))

/-- The rank-one operator is homogeneous in the functional. -/
lemma rankOneSection_smul_right {U : C}
    (a : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) (f :
      F.val.obj (op U))
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    rankOneSection 𝒪 h𝒪 f (a • lam) = a • rankOneSection 𝒪 h𝒪 f lam := by
  refine internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦ ?_
  refine Eq.trans ?_ (internalHom_smul_app_apply 𝒪 F.val F.val U a
    (rankOneSection 𝒪 h𝒪 f lam) V g).symm
  rw [fRestr_eq_resRing, rankOneSection_app, rankOneSection_app, dualApp_smul_left]
  exact mul_smul (β := F.val.obj (op V.unop.left)) _ _ _

/-- The rank-one operator is natural: restricting the section and the functional from `X` to `Y` and
then forming the rank-one operator is restricting the rank-one operator. -/
lemma rankOneSection_naturality {X Y : Cᵒᵖ} (i : X ⟶ Y) (f : F.val.obj X)
    (lam : (dualSheaf 𝒪 h𝒪 F).val.obj X) :
    rankOneSection 𝒪 h𝒪 (U := Y.unop) ((F.val.map i).hom f)
        (ConcreteCategory.hom ((dualSheaf 𝒪 h𝒪 F).val.map i) lam) =
      ConcreteCategory.hom ((sheafHom 𝒪 h𝒪 F F).val.map i)
        (rankOneSection 𝒪 h𝒪 (U := X.unop) f lam) := by
  refine internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦ ?_
  refine (rankOneSection_app 𝒪 h𝒪 _ _ V g).trans ?_
  refine Eq.trans ?_ (internalHom_map_app_apply 𝒪 F.val F.val i
    (rankOneSection 𝒪 h𝒪 (U := X.unop) f lam) V g).symm
  refine Eq.trans ?_ (rankOneSection_app 𝒪 h𝒪 (U := X.unop) f lam
    (op ((Over.map i.unop).obj V.unop)) g).symm
  exact congrArg (@SMul.smul
    ((TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op V.unop.left))
    (F.val.obj (op V.unop.left)) inferInstance
    (dualApp lam (op ((Over.map i.unop).obj V.unop)) g))
    (resSection_map 𝒪 h𝒪 (L := F) i.unop V f)

attribute [local instance] monoidalCategoryPresheafOfModules

/-- The rank-one map `F ⊗ F^∨ ⟶ SheafHom(F, F)`, as a morphism out of the pointwise tensor product
of presheaves of modules. -/
noncomputable def endPresheaf (F : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    F.val ⊗ (dualSheaf 𝒪 h𝒪 F).val ⟶ (sheafHom 𝒪 h𝒪 F F).val := by
  refine PresheafOfModules.Hom.mk (fun X ↦ ?_) ?_
  · exact ModuleCat.MonoidalCategory.tensorLift
      (fun (f : F.val.obj X) (lam : (dualSheaf 𝒪 h𝒪 F).val.obj X) ↦
        rankOneSection 𝒪 h𝒪 (U := X.unop) f lam)
      (fun f f' lam ↦ rankOneSection_add_left 𝒪 h𝒪 f f' lam)
      (fun a f lam ↦ rankOneSection_smul_left 𝒪 h𝒪 a f lam)
      (fun f lam mu ↦ rankOneSection_add_right 𝒪 h𝒪 f lam mu)
      (fun a f lam ↦ rankOneSection_smul_right 𝒪 h𝒪 a f lam)
  · intro X Y i
    exact ModuleCat.MonoidalCategory.tensor_ext fun f lam ↦
      rankOneSection_naturality 𝒪 h𝒪 i f lam

/-- The rank-one map sends the pure tensor `f ⊗ lam` to the rank-one operator `g ↦ lam(g) • f`. -/
@[simp]
lemma endPresheaf_tmul (F : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (U : Cᵒᵖ) (f : F.val.obj U) (lam : (dualSheaf 𝒪 h𝒪 F).val.obj U) :
    ((endPresheaf 𝒪 h𝒪 F).app U).hom
        (f ⊗ₜ[(ringPresheaf 𝒪).obj U] lam) =
      rankOneSection 𝒪 h𝒪 (U := U.unop) f lam := rfl

/-- The value of a section of `SheafHom(F, F)` over `U` on a section of `F` over `U`. -/
noncomputable def endEval {U : C} (a : (sheafHom 𝒪 h𝒪 F F).val.obj (op U))
    (x : F.val.obj (op U)) : F.val.obj (op U) :=
  evalSection 𝒪 F.val F.val (op U) a x

/-- Evaluation of sections of `SheafHom(F, F)` is additive in the endomorphism. -/
lemma endEval_add {U : C} (a a' : (sheafHom 𝒪 h𝒪 F F).val.obj (op U))
    (x : F.val.obj (op U)) :
    endEval 𝒪 h𝒪 (a + a') x = endEval 𝒪 h𝒪 a x + endEval 𝒪 h𝒪 a' x := rfl

/-- Components of a finite sum of sections of `SheafHom(F, G)`. -/
lemma internalHom_sum_app_apply {U : C}
    {G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
      {ι : Type*}
    (s : Finset ι) (a : ι → (sheafHom 𝒪 h𝒪 F G).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : F.val.obj (op V.unop.left)) :
    ((∑ i ∈ s, a i).app V).hom g = ∑ i ∈ s, ((a i).app V).hom g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, internalHom_add_app_apply, ih]

variable (F)

/-- A finite dual basis for `F` over an object `U` of the site. -/
structure FiniteDualBasis (U : C) (I : Type*) [Fintype I] where
  /-- The basis sections of `F` over `U`. -/
  e : I → F.val.obj (op U)
  /-- The dual coordinates, sections of `F^∨` over `U`. -/
  lam : I → (dualSheaf 𝒪 h𝒪 F).val.obj (op U)
  /-- The dual-basis identity: on every object `V` of `C/U` the restrictions of `e` generate,
  with the components of `lam` as coordinates. -/
  span (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ∑ i, dualApp (lam i) V g • resSection V (e i) = g

variable {F}

namespace FiniteDualBasis

variable {U : C} {I : Type*} [Fintype I]

/-- `span` read off at the terminal object of `C/U`: a section of `F` over `U` is the combination of
the basis sections with its own coordinates. -/
lemma coord_smul (b : FiniteDualBasis 𝒪 h𝒪 F U I) (g : F.val.obj (op U)) :
    ∑ i, dualEval (b.lam i) g • b.e i = g := by
  refine Eq.trans ?_ (b.span (op (Over.mk (𝟙 U))) g)
  exact Finset.sum_congr rfl fun i _ ↦
    (congrArg (dualEval (b.lam i) g • ·) (resSection_self (b.e i)).symm)

/-- A family of sections of `SheafHom(F, G)` whose components are those of `a` on the terms of the
dual-basis expansion sums to `a`. -/
private lemma sum_eq_of_span {G : SheafOfModules.{max u v}
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (b : FiniteDualBasis 𝒪 h𝒪 F U I) (a : (sheafHom 𝒪 h𝒪 F G).val.obj (op U))
    (σ : I → (sheafHom 𝒪 h𝒪 F G).val.obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) (i : I),
      ((σ i).app V).hom g = (a.app V).hom (dualApp (b.lam i) V g • resSection V (b.e i))) :
    ∑ i, σ i = a := by
  refine internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦ ?_
  refine (internalHom_sum_app_apply 𝒪 h𝒪 Finset.univ σ V g).trans ?_
  refine Eq.trans ?_ (congrArg (a.app V).hom (b.span V g))
  refine Eq.trans ?_ (map_sum (a.app V).hom _ Finset.univ).symm
  exact Finset.sum_congr rfl fun i _ ↦ h V g i

/-- A finite dual basis reproduces every section of the dual. -/
lemma eq_sum_smul_lam (b : FiniteDualBasis 𝒪 h𝒪 F U I)
    (l : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    ∑ i, dualEval l (b.e i) • b.lam i = l := by
  refine sum_eq_of_span 𝒪 h𝒪 b l _ fun V g i ↦ ?_
  refine Eq.trans ?_ (dualApp_smul l V (dualApp (b.lam i) V g) (resSection V (b.e i))).symm
  refine (dualApp_smul_left 𝒪 h𝒪 (dualEval l (b.e i)) (b.lam i) V g).trans ?_
  refine Eq.trans (congrArg (· * dualApp (b.lam i) V g)
    (dualApp_resSection l V (b.e i)).symm) ?_
  exact mul_comm _ _

/-- A finite dual basis restricts along any morphism of the site: being a summand of a finite free
sheaf of modules is stable under restriction. -/
noncomputable def restrict (b : FiniteDualBasis 𝒪 h𝒪 F U I) {W : C} (k : W ⟶ U) :
    FiniteDualBasis 𝒪 h𝒪 F W I where
  e i := (F.val.map k.op).hom (b.e i)
  lam i := ConcreteCategory.hom ((dualSheaf 𝒪 h𝒪 F).val.map k.op) (b.lam i)
  span V g := by
    refine Eq.trans ?_ (b.span (op ((Over.map k).obj V.unop)) g)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (@SMul.smul
      ((TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op V.unop.left))
      (F.val.obj (op V.unop.left)) inferInstance
      (dualApp (b.lam i) (op ((Over.map k).obj V.unop)) g))
      (resSection_map 𝒪 h𝒪 k V (b.e i))

/-- The rank-one map sends `∑ i, a (e i) ⊗ lam i` back to the endomorphism `a`. -/
private lemma endPresheaf_app_sum_endEval_tmul (b : FiniteDualBasis 𝒪 h𝒪 F U I)
    (a : (sheafHom 𝒪 h𝒪 F F).val.obj (op U)) :
    ((endPresheaf 𝒪 h𝒪 F).app (op U)).hom
        (∑ i, endEval 𝒪 h𝒪 a (b.e i)
          ⊗ₜ[(ringPresheaf 𝒪).obj (op U)]
          b.lam i) = a := by
  refine (map_sum ((endPresheaf 𝒪 h𝒪 F).app (op U)).hom _ Finset.univ).trans ?_
  refine sum_eq_of_span 𝒪 h𝒪 b a _ fun V g i ↦ ?_
  refine (rankOneSection_app 𝒪 h𝒪 (endEval 𝒪 h𝒪 a (b.e i)) (b.lam i) V g).trans ?_
  refine Eq.trans ?_ ((a.app V).hom.map_smul _ _).symm
  exact congrArg (dualApp (b.lam i) V g • ·)
    (internalHom_app_restrict 𝒪 F.val F.val U a V (b.e i)).symm

/-- The rank-one operator of `f ⊗ l` takes `x` to `l(x) • f`. -/
private lemma endEval_endPresheaf_app_tmul (f x : F.val.obj (op U))
    (l : (dualSheaf 𝒪 h𝒪 F).val.obj (op U)) :
    endEval 𝒪 h𝒪 (((endPresheaf 𝒪 h𝒪 F).app (op U)).hom
      (f ⊗ₜ[(ringPresheaf 𝒪).obj (op U)] l)) x = dualEval l x • f := by
  refine (rankOneSection_app 𝒪 h𝒪 f l (op (Over.mk (𝟙 U))) x).trans ?_
  rw [dualApp_self, resSection_self]

/-- Every tensor `t` is recovered from its image `a` under the rank-one map as `∑ i, a (e i) ⊗ lam
i`. -/
private lemma sum_endEval_endPresheaf_app_tmul (b : FiniteDualBasis 𝒪 h𝒪 F U I)
    (t : (F.val ⊗ (dualSheaf 𝒪 h𝒪 F).val).obj (op U)) :
    (∑ i, endEval 𝒪 h𝒪 (((endPresheaf 𝒪 h𝒪 F).app (op U)).hom t) (b.e i)
      ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] b.lam i)
        = t := by
  induction t using TensorProduct.inductionOn with
  | tmul f l =>
    have hstep : ∀ i : I,
        endEval 𝒪 h𝒪 (((endPresheaf 𝒪 h𝒪 F).app (op U)).hom
              (f ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op
                U)] l)) (b.e i)
            ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)]
              b.lam i =
          f ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)]
            (dualEval l (b.e i) • b.lam i) := fun i ↦
      (congrArg (· ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op
        U)] b.lam i)
        (endEval_endPresheaf_app_tmul 𝒪 h𝒪 f (b.e i) l)).trans (TensorProduct.smul_tmul _ _ _)
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ hstep i) ?_
    refine Eq.trans (TensorProduct.tmul_sum f Finset.univ
      (fun i ↦ dualEval l (b.e i) • b.lam i)).symm ?_
    exact congrArg (f ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj
      (op U)] ·)
      (b.eq_sum_smul_lam 𝒪 h𝒪 l)
  | add t s ht hs =>
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ht hs))
    refine Eq.trans (congrArg
      (· ⊗ₜ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] b.lam
        i)
      ((congrArg (fun z ↦ endEval 𝒪 h𝒪 z (b.e i))
          (map_add ((endPresheaf 𝒪 h𝒪 F).app (op U)).hom t s)).trans
        (endEval_add 𝒪 h𝒪 _ _ (b.e i)))) ?_
    exact TensorProduct.add_tmul _ _ _

end FiniteDualBasis

/-- A finite dual basis makes the rank-one map bijective on sections over `U`. -/
theorem bijective_endPresheaf_app_of_finiteDualBasis {U : C} {I : Type*} [Fintype I]
    (b : FiniteDualBasis 𝒪 h𝒪 F U I) :
    Function.Bijective ((endPresheaf 𝒪 h𝒪 F).app (op U)).hom := by
  refine ⟨fun t t' h ↦ ?_, fun a ↦ ⟨_, b.endPresheaf_app_sum_endEval_tmul 𝒪 h𝒪 a⟩⟩
  rw [← b.sum_endEval_endPresheaf_app_tmul 𝒪 h𝒪 t, ← b.sum_endEval_endPresheaf_app_tmul 𝒪 h𝒪 t',
    h]

/-! ### Local bijectivity of the rank-one map -/

/-- The rank-one map is locally injective when `F` has finite dual bases on a family covering the
final object. -/
theorem isLocallyInjective_endPresheaf {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    PresheafOfModules.IsLocallyInjective J (endPresheaf 𝒪 h𝒪 F) := by
  constructor
  intro Z x y h
  refine J.superset_covering ?_ (hX Z.unop)
  rintro W p ⟨k, ⟨q⟩⟩
  have hbij := bijective_endPresheaf_app_of_finiteDualBasis 𝒪 h𝒪 ((b k).restrict 𝒪 h𝒪 q)
  have hn : ∀ t : (F.val ⊗ (dualSheaf 𝒪 h𝒪 F).val).obj Z,
      ((endPresheaf 𝒪 h𝒪 F).app (op W)).hom
          (((F.val ⊗ (dualSheaf 𝒪 h𝒪 F).val).map p.op).hom t) =
        ConcreteCategory.hom ((sheafHom 𝒪 h𝒪 F F).val.map p.op)
          (((endPresheaf 𝒪 h𝒪 F).app Z).hom t) :=
    fun t ↦ PresheafOfModules.naturality_apply (endPresheaf 𝒪 h𝒪 F) p.op t
  exact hbij.injective <| (hn x).trans <|
    (congrArg (ConcreteCategory.hom ((sheafHom 𝒪 h𝒪 F F).val.map p.op)) h).trans (hn y).symm

/-- The rank-one map is locally surjective when `F` has finite dual bases on a family covering the
final object. -/
theorem isLocallySurjective_endPresheaf {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    PresheafOfModules.IsLocallySurjective J (endPresheaf 𝒪 h𝒪 F) := by
  constructor
  intro Z s
  refine J.superset_covering ?_ (hX Z)
  rintro W p ⟨k, ⟨q⟩⟩
  exact (bijective_endPresheaf_app_of_finiteDualBasis 𝒪 h𝒪
    ((b k).restrict 𝒪 h𝒪 q)).surjective _

/-! ### The canonical coevaluation -/

/-- The global section of `SheafHom(F, F)` whose value over every object is the identity. -/
noncomputable def identitySections
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    (sheafHom 𝒪 h𝒪 F F).val.sections :=
  PresheafOfModules.sectionsMk (fun U ↦ 𝟙 ((restrFun 𝒪 U.unop).obj F.val)) (by
    intro U W i
    exact internalHom_ext 𝒪 h𝒪 _ _ fun V g ↦
      internalHom_map_app_apply 𝒪 F.val F.val i (𝟙 ((restrFun 𝒪 U.unop).obj F.val)) V g)

/-- The identity endomorphism as a global section of `SheafHom(F, F)`: the morphism `𝒪 ⟶ SheafHom(F,
F)` whose value on every object is the identity of the restricted sheaf. -/
noncomputable def identityEndomorphism
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⟶ sheafHom
      𝒪 h𝒪 F F :=
  (sheafHom 𝒪 h𝒪 F F).unitHomEquiv.symm (identitySections 𝒪 h𝒪 F)

/-- The value of the identity endomorphism at the unit section over `U` is the identity of `F|_U`.
-/
lemma identityEndomorphism_app_one
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (U : C) :
    ((identityEndomorphism 𝒪 h𝒪 F).val.app (op U)).hom
        (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) =
      𝟙 ((restrFun 𝒪 U).obj F.val) :=
  (SheafOfModules.unitHomEquiv_apply_coe (sheafHom 𝒪 h𝒪 F F)
    ((sheafHom 𝒪 h𝒪 F F).unitHomEquiv.symm (identitySections 𝒪 h𝒪 F)) (op U)).symm.trans
      (congrArg (fun t : (sheafHom 𝒪 h𝒪 F F).val.sections ↦ t.eval (op U))
        ((sheafHom 𝒪 h𝒪 F F).unitHomEquiv.apply_symm_apply (identitySections 𝒪 h𝒪 F)))

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-- The canonical rank-one morphism `F ⊗ F^∨ ⟶ SheafHom(F, F)` of sheaves of modules. -/
noncomputable def tensorDualToEndomorphism
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj
        (dualSheaf 𝒪 h𝒪 F) ⟶ sheafHom 𝒪 h𝒪 F F :=
  ((Tensor.sheafificationForgetAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).homEquiv
    ((_root_.PresheafOfModules.tensorObj (O := 𝒪) (F.val) ((dualSheaf 𝒪 h𝒪 F).val)))
    (sheafHom 𝒪 h𝒪 F F)).symm (endPresheaf 𝒪 h𝒪 F)

/-- A local pure tensor, viewed in the tensor product sheaf through the sheafification unit. -/
noncomputable def toTensorSheafSection
    (F G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) (V : Cᵒᵖ)
    (t : ((_root_.PresheafOfModules.tensorObj (O := 𝒪) (F.val) (G.val))).obj V) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj
        G).val.obj V :=
  ((Tensor.sheafificationForgetAdjunction
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
    ((_root_.PresheafOfModules.tensorObj (O := 𝒪) (F.val) (G.val)))).app V t

/-- The canonical morphism `F ⊗ F^∨ ⟶ SheafHom(F, F)` composed with the sheafification unit is
`DCAG.SheafOfModules.endPresheaf`. -/
theorem unit_comp_tensorDualToEndomorphism_val
    (F : SheafOfModules.{max u v}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (Tensor.sheafificationForgetAdjunction
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
        (_root_.PresheafOfModules.tensorObj (O := 𝒪) F.val (dualSheaf 𝒪 h𝒪 F).val) ≫
      (tensorDualToEndomorphism 𝒪 h𝒪 F).val = endPresheaf 𝒪 h𝒪 F :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The canonical morphism on a local pure tensor is the rank-one operator. -/
@[stacks 0FNV "the rank-one map on sections",
  stacks 0FNY "the rank-one map on sections"]
theorem tensorDualToEndomorphism_toTensorSheafSection
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (U : Cᵒᵖ)
    (f : F.val.obj U) (lam : (dualSheaf 𝒪 h𝒪 F).val.obj U) :
    ((tensorDualToEndomorphism 𝒪 h𝒪 F).val.app U).hom
        (toTensorSheafSection 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) U
          (f ⊗ₜ[(ringPresheaf 𝒪).obj U] lam)) =
      rankOneSection 𝒪 h𝒪 (U := U.unop) f lam :=
  (PresheafOfModules.comp_app_apply _ _ U _).symm.trans
    (PresheafOfModules.hom_congr_apply (unit_comp_tensorDualToEndomorphism_val 𝒪 h𝒪 F) U _)

/-- Sheafification inverts the rank-one map, when `F` has finite dual bases on a family covering the
final object. -/
theorem isIso_sheafify_map_endPresheaf {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify 𝒪 h𝒪).map (endPresheaf 𝒪 h𝒪 F)) :=
      by
  have hI := isLocallyInjective_endPresheaf 𝒪 h𝒪 hX b
  have hS := isLocallySurjective_endPresheaf 𝒪 h𝒪 hX b
  have := hI
  have := hS
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))]
  exact (J.W_iff _).mp (J.W_of_isLocallyBijective
    ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).obj).map
      (endPresheaf 𝒪 h𝒪 F)))

/-- `F ⊗ F^∨ ⟶ SheafHom(F, F)` is an isomorphism when `F` has finite dual bases on a family covering
the final object — that is, when `F` is locally a direct summand of a finite free sheaf of modules.
-/
@[stacks 0FNV "the rank-one map is an isomorphism",
  sga "5 IIIB 5.0" "partial"]
theorem isIso_tensorDualToEndomorphism {K : Type*} {X : K → C} (hX : J.CoversTop X)
    {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    IsIso (tensorDualToEndomorphism 𝒪 h𝒪 F) :=
  (congrArg IsIso (Adjunction.homEquiv_counit _ _ _ _)).mpr
    (IsIso.comp_isIso'
      ((Tensor.isIso_sheafification_map_iff
        (R := ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩) _).mpr
        (isIso_sheafify_map_endPresheaf 𝒪 h𝒪 hX b))
      (NatIso.isIso_app_of_isIso (Tensor.sheafificationForgetAdjunction
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).counit _))

/-- The coevaluation `𝒪 ⟶ F ⊗ F^∨` of a sheaf of modules which is locally a direct summand of a
finite free one: the inverse image of the identity under `F ⊗ F^∨ ≅ SheafHom(F, F)`. -/
@[stacks 0FNV "the coevaluation"]
noncomputable def coevaluation
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⟶
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v}
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj
          (dualSheaf 𝒪 h𝒪 F) :=
  identityEndomorphism 𝒪 h𝒪 F ≫ inv (tensorDualToEndomorphism 𝒪 h𝒪 F)
    (I := isIso_tensorDualToEndomorphism 𝒪 h𝒪 (F := F) hX b)

/-- Coevaluation composed with the rank-one isomorphism is the identity endomorphism. -/
theorem coevaluation_comp_tensorDualToEndomorphism
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k)) :
    coevaluation 𝒪 h𝒪 F hX b ≫ tensorDualToEndomorphism 𝒪 h𝒪 F =
      identityEndomorphism 𝒪 h𝒪 F := by
  change (identityEndomorphism 𝒪 h𝒪 F ≫ inv (tensorDualToEndomorphism 𝒪 h𝒪 F)
    (I := isIso_tensorDualToEndomorphism 𝒪 h𝒪 (F := F) hX b)) ≫
      tensorDualToEndomorphism 𝒪 h𝒪 F = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun morphism ↦ identityEndomorphism 𝒪 h𝒪 F ≫ morphism)
      (IsIso.inv_hom_id (tensorDualToEndomorphism 𝒪 h𝒪 F)
        (I := isIso_tensorDualToEndomorphism 𝒪 h𝒪 (F := F) hX b))).trans (Category.comp_id _))

/-- The local formula for the canonical coevaluation. -/
@[stacks 0FNV "the coevaluation on sections"]
theorem coevaluation_app_one_eq_sum_of_dualBasis
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    {K : Type*} {X : K → C} (hX : J.CoversTop X) {I : K → Type*} [∀ k, Fintype (I k)]
    (b : ∀ k, FiniteDualBasis 𝒪 h𝒪 F (X k) (I k))
    (U : C) {I' : Type*} [Fintype I'] (c : FiniteDualBasis 𝒪 h𝒪 F U I') :
    ((coevaluation 𝒪 h𝒪 F hX b).val.app (op U)).hom
        (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) =
      ∑ i : I', toTensorSheafSection 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) (op U)
        (c.e i ⊗ₜ[(ringPresheaf 𝒪).obj (op U)]
          c.lam i) := by
  have hval : IsIso (tensorDualToEndomorphism 𝒪 h𝒪 F).val :=
    @Functor.map_isIso _ _ _ _ _ _
      (SheafOfModules.forget (TensorSheafification.structureSheaf 𝒪 h𝒪))
      (tensorDualToEndomorphism 𝒪 h𝒪 F) (isIso_tensorDualToEndomorphism 𝒪 h𝒪 (F := F) hX b)
  refine PresheafOfModules.injective_of_mono (tensorDualToEndomorphism 𝒪 h𝒪 F).val (op U) ?_
  -- The left-hand side is sent to the identity endomorphism, by definition of coevaluation.
  have hcoev : ((tensorDualToEndomorphism 𝒪 h𝒪 F).val.app (op U)).hom
      (((coevaluation 𝒪 h𝒪 F hX b).val.app (op U)).hom
        (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U))) =
        𝟙 ((restrFun 𝒪 U).obj F.val) := by
    refine Eq.trans ?_ (identityEndomorphism_app_one 𝒪 h𝒪 F U)
    exact congrArg
      (fun φ : SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)
        ⟶ sheafHom 𝒪 h𝒪 F F =>
        (φ.val.app (op U)).hom (1 : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
          h𝒪).obj.obj (op U)))
      (coevaluation_comp_tensorDualToEndomorphism 𝒪 h𝒪 F hX b)
  -- The right-hand side is sent to `∑ i, rankOneSection (e i) (lam i)`, which is the identity
  -- by the dual-basis identity.
  have hsum : ((tensorDualToEndomorphism 𝒪 h𝒪 F).val.app (op U)).hom
      (∑ i : I', toTensorSheafSection 𝒪 h𝒪 F (dualSheaf 𝒪 h𝒪 F) (op U)
        (c.e i ⊗ₜ[(ringPresheaf 𝒪).obj (op U)]
          c.lam i)) =
        𝟙 ((restrFun 𝒪 U).obj F.val) := by
    refine (map_sum ((tensorDualToEndomorphism 𝒪 h𝒪 F).val.app (op U)).hom _ Finset.univ).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
      tensorDualToEndomorphism_toTensorSheafSection 𝒪 h𝒪 F (op U) (c.e i) (c.lam i)) ?_
    exact c.sum_eq_of_span 𝒪 h𝒪 _ _ fun V g i ↦ rankOneSection_app 𝒪 h𝒪 (c.e i) (c.lam i) V g
  exact hcoev.trans hsum.symm

end Sheafification

end RankOne

end DCAG.SheafOfModules

end
