/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The sheaf-hom of two sheaves of modules, the dual sheaf, and the evaluation pairing

## Main definitions

* `DCAG.SheafOfModules.evalSection`: the evaluation pairing on sections.
* `DCAG.SheafOfModules.sheafHom`: the sheaf-hom of two sheaves of modules.
* `DCAG.SheafOfModules.dualSheaf`: the dual of a sheaf of modules, `F^∨ = SheafHom(F, 𝒪)`: the
  sheaf-hom into the structure sheaf.
* `DCAG.SheafOfModules.evalPresheaf`: the evaluation pairing `SheafHom(F, G) ⊗ F ⟶ G`, as a morphism
  out of the pointwise tensor product of presheaves of modules.
* `DCAG.SheafOfModules.evaluationPresheaf`: the evaluation pairing of a sheaf of modules with its
  dual, `F^∨ ⊗ F ⟶ 𝒪`, as a morphism of presheaves of modules.
* `DCAG.SheafOfModules.resSection`: the restriction of a section of `L` from `U` to an object `V` of
  the slice site `C/U`.
* `DCAG.SheafOfModules.resRing`: the restriction of a section of the structure sheaf from `U` to an
  object `V` of `C/U`.
* `DCAG.SheafOfModules.dualApp`: the component at `V` of a section of the dual `L^∨` over `U`,
  applied to a section of `L` over `V.left`.
* `DCAG.SheafOfModules.dualEval`: the value of a section of the dual `L^∨` over `U` on a section of
  `L` over `U`.
* `DCAG.SheafOfModules.DualBasisOne`: a rank-one dual basis for `L` over an object `U` of the site.
* `DCAG.SheafOfModules.DualBasisOne.restrict`: a rank-one dual basis restricts along any morphism of
  the site.
* `DCAG.SheafOfModules.evaluation`: the evaluation pairing of sheaves of modules, `F^∨ ⊗_𝒪 F ⟶ 𝒪`.

## Main results

* `DCAG.SheafOfModules.evalSection_naturality`: the evaluation pairing commutes with the restriction
  maps.
* `DCAG.SheafOfModules.internalHom_app_restrict`: the component of a section `α` of the internal hom
  at an object `V` of the slice site, applied to a section restricted from `U`, is the restriction
  of `evalSection 𝒪 F G U α x`.
* `DCAG.SheafOfModules.commRingStructureSheafObj`: the sections of the structure sheaf form a
  commutative ring.
* `DCAG.SheafOfModules.resSection_self`: Restricting to the terminal object of `C/U` does nothing.
* `DCAG.SheafOfModules.dualApp_self`: At the terminal object of `C/U`, the component of a section of
  the dual is its value.
* `DCAG.SheafOfModules.dualApp_smul`: the components of a section of the dual are linear.
* `DCAG.SheafOfModules.eq_zero_of_dualApp`: a section of the dual whose components all vanish is
  zero.
* `DCAG.SheafOfModules.dualApp_resSection`: the value of a section of the dual at a restricted
  section is the restriction of its value.
* `DCAG.SheafOfModules.DualBasisOne.coord_smul`: `span` read off at the terminal object of `C/U`: a
  section of `L` over `U` is its own coordinate times `e`.
* `DCAG.SheafOfModules.DualBasisOne.eq_zero_of_eval_e`: a section of `L^∨` over `U` which kills `e`
  is zero: `e` generates `L|_U`, so a section of the dual is determined by its value on `e`.
* `DCAG.SheafOfModules.bijective_evaluationPresheaf_app_of_dualBasisOne`: the evaluation pairing is
  bijective over an object with a dual basis of rank one.
* `DCAG.SheafOfModules.resSection_map`: Restricting a section twice is restricting along the
  relocalized object.
* `DCAG.SheafOfModules.dualApp_map`: the components of a restricted section of the dual are the
  components of the original at the relocalized objects.
* `DCAG.SheafOfModules.isLocallyInjective_evaluationPresheaf`: the evaluation pairing is locally
  injective when `L` has rank-one dual bases on a family covering the final object.
* `DCAG.SheafOfModules.isLocallySurjective_evaluationPresheaf`: the evaluation pairing is locally
  surjective when `L` has rank-one dual bases on a family covering the final object.
* `DCAG.SheafOfModules.isIso_sheafify_map_evaluationPresheaf`: sheafification inverts the evaluation
  pairing of `L` with its dual, when `L` has rank-one dual bases on a family covering the final
  object.
* `DCAG.SheafOfModules.isInvertible_of_dualBasisOne`: a sheaf of modules with rank-one dual bases on
  a covering family is invertible.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FNY](https://stacks.math.columbia.edu/tag/0FNY)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open DCAG (ringPresheaf)

universe v u

namespace DCAG.SheafOfModules

section Presheaf

variable {C : Type u} [Category.{v} C] (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (F G : PresheafOfModules.{max u v} (ringPresheaf 𝒪))

/-- The component at `W` of the restriction of a section `α` of `internalHom 𝒪 F G` along `i` is the
component of `α` at the image of `W`. -/
lemma internalHom_map_app_apply {X Y : Cᵒᵖ} (i : X ⟶ Y) (α : (internalHom 𝒪 F G).obj X)
    (W : (Over Y.unop)ᵒᵖ) (x : ((restrFun 𝒪 Y.unop).obj F).obj W) :
    (((ConcreteCategory.hom ((internalHom 𝒪 F G).map i) α).app W).hom x) =
      ((α.app (op ((Over.map i.unop).obj W.unop))).hom x) := rfl

/-- The module structure of the internal hom, read off on components: the action of a section `a` of
`𝒪` over `U` on `α` multiplies the component of `α` at `W` by the restriction of `a` to `W`. -/
lemma internalHom_smul_app_apply (U : C) (a : (ringPresheaf 𝒪).obj (op U))
    (α : (internalHom 𝒪 F G).obj (op U)) (W : (Over U)ᵒᵖ)
    (x : ((restrFun 𝒪 U).obj F).obj W) :
    ((((a • α : (internalHom 𝒪 F G).obj (op U))).app W).hom x) =
      fRestr 𝒪 U a W • ((α.app W).hom x) := rfl

/-- The evaluation pairing on sections. -/
noncomputable def evalSection (U : Cᵒᵖ) (α : (internalHom 𝒪 F G).obj U) (x : F.obj U) : G.obj U :=
  (α.app (op (Over.mk (𝟙 U.unop)))).hom x

/-- The value of a section of the internal hom at `x` is additive in the section. -/
lemma evalSection_add_left (U : Cᵒᵖ) (α β : (internalHom 𝒪 F G).obj U) (x : F.obj U) :
    evalSection 𝒪 F G U (α + β) x =
      evalSection 𝒪 F G U α x + evalSection 𝒪 F G U β x := rfl

/-- The value of a section of the internal hom at `x` is additive in `x`. -/
lemma evalSection_add_right (U : Cᵒᵖ) (α : (internalHom 𝒪 F G).obj U) (x y : F.obj U) :
    evalSection 𝒪 F G U α (x + y) =
      evalSection 𝒪 F G U α x + evalSection 𝒪 F G U α y :=
  map_add _ _ _

/-- The value of a section of the internal hom at `x` is linear in `x`. -/
lemma evalSection_smul_right (U : Cᵒᵖ) (a : (ringPresheaf 𝒪).obj U)
    (α : (internalHom 𝒪 F G).obj U) (x : F.obj U) :
    evalSection 𝒪 F G U α (a • x) = a • evalSection 𝒪 F G U α x :=
  (α.app (op (Over.mk (𝟙 U.unop)))).hom.map_smul a x

/-- The value of a section of the internal hom at `x` is linear in the section. -/
lemma evalSection_smul_left (U : Cᵒᵖ) (a : (ringPresheaf 𝒪).obj U)
    (α : (internalHom 𝒪 F G).obj U) (x : F.obj U) :
    evalSection 𝒪 F G U (a • α) x = a • evalSection 𝒪 F G U α x := by
  have h : ((ringPresheaf 𝒪).map (𝟙 U)).hom a = a :=
    ConcreteCategory.congr_hom ((ringPresheaf 𝒪).map_id U) a
  exact congrArg (fun r : (ringPresheaf 𝒪).obj U ↦ r • evalSection 𝒪 F G U α x) h

/-- The evaluation pairing commutes with the restriction maps. -/
lemma evalSection_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (α : (internalHom 𝒪 F G).obj U)
    (x : F.obj U) :
    evalSection 𝒪 F G V (ConcreteCategory.hom ((internalHom 𝒪 F G).map i) α)
        ((F.map i).hom x) =
      (G.map i).hom (evalSection 𝒪 F G U α x) :=
  PresheafOfModules.naturality_apply α
    (Over.homMk i.unop (by simp) :
      Over.mk (𝟙 V.unop ≫ i.unop) ⟶ Over.mk (𝟙 U.unop)).op x

/-- The component of a section `α` of the internal hom at an object `V` of the slice site, applied
to a section restricted from `U`, is the restriction of `evalSection 𝒪 F G U α x`. -/
lemma internalHom_app_restrict (U : C) (α : (internalHom 𝒪 F G).obj (op U))
    (V : (Over U)ᵒᵖ) (x : F.obj (op U)) :
    (α.app V).hom ((F.map V.unop.hom.op).hom x) =
      (G.map V.unop.hom.op).hom (evalSection 𝒪 F G (op U) α x) :=
  PresheafOfModules.naturality_apply α
    (Over.homMk V.unop.hom (Category.comp_id _) :
      V.unop ⟶ Over.mk (𝟙 U)).op x

end Presheaf

section Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

/-- The sheaf-hom of two sheaves of modules. -/
noncomputable def sheafHom
    (F G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) :
    SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) where
  val := internalHom 𝒪 F.val G.val
  isSheaf := internalHom_isSheaf 𝒪 F.val G.val G.isSheaf

/-- The presheaf underlying the sheaf-hom is the internal hom of the underlying presheaves. -/
@[simp]
lemma sheafHom_val (F G : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (sheafHom 𝒪 h𝒪 F G).val = internalHom 𝒪 F.val G.val := rfl

/-- The dual of a sheaf of modules, `F^∨ = SheafHom(F, 𝒪)`: the sheaf-hom into the structure sheaf.
-/
@[stacks 0FNV "dual_sheaf", stacks 0FNY "the dual sheaf", sga "3 III 0.6"]
noncomputable def dualSheaf
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) :=
  sheafHom 𝒪 h𝒪 F (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪))

/-- The presheaf underlying the dual sheaf is the internal hom into `𝒪`. -/
@[simp]
lemma dualSheaf_val (F : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    (dualSheaf 𝒪 h𝒪 F).val =
      internalHom 𝒪 F.val
        (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val
          := rfl

/-- The sections of the structure sheaf form a commutative ring. -/
local instance commRingStructureSheafObj (U : Cᵒᵖ) :
    CommRing ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj U) :=
  (𝒪.obj U).commRing

/-- The sections of a sheaf of modules over an object form a module over the sections of the
structure sheaf there. -/
local instance moduleStructureSheafObj
    (moduleSheaf : SheafOfModules.{max u v}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) (sectionObj : Cᵒᵖ) :
    Module ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj sectionObj)
      (moduleSheaf.val.obj sectionObj) :=
  (moduleSheaf.val.obj sectionObj).isModule

-- The monoidal structure on presheaves of modules over the structure sheaf. It is the
-- monoidal structure over the underlying presheaf of rings, which is literally the same
-- category; `TensorInvertible.lean` builds it and keeps it local, so it is re-enabled here.
attribute [local instance] monoidalCategoryPresheafOfModules

/-- The evaluation pairing `SheafHom(F, G) ⊗ F ⟶ G`, as a morphism out of the pointwise tensor
product of presheaves of modules. -/
noncomputable def evalPresheaf
    (F G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) :
    (sheafHom 𝒪 h𝒪 F G).val ⊗ F.val ⟶ G.val := by
  letI (U : Cᵒᵖ) : CommRing ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪).obj.obj U) :=
    (𝒪.obj U).commRing
  refine PresheafOfModules.Hom.mk (fun U ↦ ?_) ?_
  · exact ModuleCat.MonoidalCategory.tensorLift
      (fun (α : (sheafHom 𝒪 h𝒪 F G).val.obj U) (x : F.val.obj U) ↦
        evalSection 𝒪 F.val G.val U α x)
      (fun α β x ↦ evalSection_add_left 𝒪 F.val G.val U α β x)
      (fun a α x ↦ evalSection_smul_left 𝒪 F.val G.val U a α x)
      (fun α x y ↦ evalSection_add_right 𝒪 F.val G.val U α x y)
      (fun a α x ↦ evalSection_smul_right 𝒪 F.val G.val U a α x)
  · intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro α x
    exact evalSection_naturality 𝒪 F.val G.val i α x

/-- The evaluation pairing takes `α ⊗ x` to the value of `α` at `x`. -/
@[simp]
lemma evalPresheaf_tmul
    (F G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)) (U : Cᵒᵖ)
    (α : (sheafHom 𝒪 h𝒪 F G).val.obj U) (x : F.val.obj U) :
    ((evalPresheaf 𝒪 h𝒪 F G).app U).hom
        (α ⊗ₜ[(ringPresheaf 𝒪).obj U] x) =
      evalSection 𝒪 F.val G.val U α x := rfl

/-- The evaluation pairing of a sheaf of modules with its dual, `F^∨ ⊗ F ⟶ 𝒪`, as a morphism of
presheaves of modules. -/
noncomputable def evaluationPresheaf
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    (dualSheaf 𝒪 h𝒪 F).val ⊗ F.val ⟶
      (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val :=
  evalPresheaf 𝒪 h𝒪 F (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))

/-- The evaluation of the dual takes `α ⊗ x` to the value of `α` at `x`. -/
@[simp]
lemma evaluationPresheaf_tmul
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (U : Cᵒᵖ)
    (α : (dualSheaf 𝒪 h𝒪 F).val.obj U) (x : F.val.obj U) :
    ((evaluationPresheaf 𝒪 h𝒪 F).app U).hom
        (α ⊗ₜ[(ringPresheaf 𝒪).obj U] x) =
      evalSection 𝒪 F.val
        (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val U
          α x := rfl

/-! ### Rank-one dual bases

`resSection`, `resRing` and `dualApp` fix the types: a section of `L|_U` over `V`, an element of
`L.val.obj (op V.left)` and the value of a restriction map have one carrier, but different
`ModuleCat` indices. -/

variable {𝒪 h𝒪} {L : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

/-- The restriction of a section of `L` from `U` to an object `V` of the slice site `C/U`. -/
noncomputable def resSection {U : C} (V : (Over U)ᵒᵖ) (x : L.val.obj (op U)) :
    L.val.obj (op V.unop.left) :=
  (L.val.map V.unop.hom.op).hom x

/-- The restriction of a section of the structure sheaf from `U` to an object `V` of `C/U`. -/
noncomputable def resRing {U : C} (V : (Over U)ᵒᵖ)
    (r : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)) :
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op V.unop.left) :=
  ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.map V.unop.hom.op).hom r

/-- The component at `V` of a section of the dual `L^∨` over `U`, applied to a section of `L` over
`V.left`. -/
noncomputable def dualApp {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (g : L.val.obj (op V.unop.left)) :
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op V.unop.left) :=
  (lam.app V).hom g

/-- The value of a section of the dual `L^∨` over `U` on a section of `L` over `U`. -/
noncomputable def dualEval {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U))
    (x : L.val.obj (op U)) : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).obj.obj (op U) :=
  evalSection 𝒪 L.val (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val (op U) lam x

/-- Restricting to the terminal object of `C/U` does nothing. -/
lemma resSection_self {U : C} (x : L.val.obj (op U)) :
    resSection (L := L) (op (Over.mk (𝟙 U))) x = x :=
  ConcreteCategory.congr_hom (L.val.presheaf.map_id (op U)) x

/-- At the terminal object of `C/U`, the component of a section of the dual is its value. -/
lemma dualApp_self {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)) (x : L.val.obj (op U)) :
    dualApp lam (op (Over.mk (𝟙 U))) x = dualEval lam x := rfl

/-- The components of a section of the dual are linear. -/
lemma dualApp_smul {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (c : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op V.unop.left))
    (g : L.val.obj (op V.unop.left)) :
    dualApp lam V (c • g) = c * dualApp lam V g :=
  (lam.app V).hom.map_smul c g

/-- A section of the dual whose components all vanish is zero. -/
lemma eq_zero_of_dualApp {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (g : L.val.obj (op V.unop.left)), dualApp lam V g = 0) :
    lam = 0 :=
  PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ h V g)

/-- The value of a section of the dual at a restricted section is the restriction of its value. -/
lemma dualApp_resSection {U : C} (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)) (V : (Over U)ᵒᵖ)
    (x : L.val.obj (op U)) :
    dualApp lam V (resSection V x) = resRing V (dualEval lam x) :=
  internalHom_app_restrict 𝒪 L.val
    (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val U lam
      V x

variable (𝒪 h𝒪)

/-- A rank-one dual basis for `L` over an object `U` of the site. -/
structure DualBasisOne (L : SheafOfModules.{max u v}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (U : C) where
  /-- The basis section of `L` over `U`. -/
  e : L.val.obj (op U)
  /-- The dual coordinate, a section of `L^∨` over `U`. -/
  lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)
  /-- `e` generates: every section of `L` over an object `V` of `C/U` is its own coordinate
  times the restriction of `e`. -/
  span (V : (Over U)ᵒᵖ) (g : L.val.obj (op V.unop.left)) :
    dualApp lam V g • resSection V e = g
  /-- `lam` is dual to `e`. -/
  eval_self : dualEval lam e = 1

namespace DualBasisOne

variable {𝒪 h𝒪} {U : C}

/-- `span` read off at the terminal object of `C/U`: a section of `L` over `U` is its own coordinate
times `e`. -/
lemma coord_smul (b : DualBasisOne 𝒪 h𝒪 L U) (g : L.val.obj (op U)) :
    dualEval b.lam g • b.e = g := by
  have h := b.span (op (Over.mk (𝟙 U))) g
  rw [resSection_self, dualApp_self] at h
  exact h

/-- A section of `L^∨` over `U` which kills `e` is zero: `e` generates `L|_U`, so a section of the
dual is determined by its value on `e`. -/
lemma eq_zero_of_eval_e (b : DualBasisOne 𝒪 h𝒪 L U)
    (μ : (dualSheaf 𝒪 h𝒪 L).val.obj (op U)) (hμ : dualEval μ b.e = 0) : μ = 0 := by
  refine eq_zero_of_dualApp μ fun V g ↦ ?_
  rw [← b.span V g, dualApp_smul, dualApp_resSection, hμ]
  change _ * ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.map
    V.unop.hom.op).hom 0 = 0
  rw [map_zero, mul_zero]

end DualBasisOne

/-- Let `e` generate `L` over `U`, with dual coordinate `lam`.  Each section over `U` of the
presheaf tensor product of the dual of `L` with `L` is of the form `μ ⊗ e`. -/
private theorem exists_eq_tmul_e {U : C} (b : DualBasisOne 𝒪 h𝒪 L U)
    (t : ((dualSheaf 𝒪 h𝒪 L).val ⊗ L.val).obj (op U)) :
    ∃ μ : (dualSheaf 𝒪 h𝒪 L).val.obj (op U),
      t = μ ⊗ₜ[(TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] b.e := by
  induction t using TensorProduct.inductionOn with
  | tmul μ g =>
    exact ⟨dualEval b.lam g • μ, ((TensorProduct.smul_tmul _ _ _).trans
      (congrArg (μ ⊗ₜ[(TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] ·)
        (b.coord_smul g))).symm⟩
  | add t s ht hs =>
    obtain ⟨μ, hμ⟩ := ht
    obtain ⟨ν, hν⟩ := hs
    exact ⟨μ + ν, (congrArg₂ (· + ·) hμ hν).trans (TensorProduct.add_tmul _ _ _).symm⟩

/-- The evaluation pairing is bijective over an object with a dual basis of rank one. -/
theorem bijective_evaluationPresheaf_app_of_dualBasisOne {U : C}
    (b : DualBasisOne 𝒪 h𝒪 L U) :
    Function.Bijective ((evaluationPresheaf 𝒪 h𝒪 L).app (op U)).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨μ, rfl⟩ := exists_eq_tmul_e 𝒪 h𝒪 b t
    have hμ : μ = 0 := b.eq_zero_of_eval_e μ ht
    exact (congrArg (· ⊗ₜ[(TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] b.e)
      hμ).trans (TensorProduct.zero_tmul _ _)
  · have key : ∀ r : (TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U),
        ∃ t, ((evaluationPresheaf 𝒪 h𝒪 L).app (op U)).hom t = r := fun r ↦
      ⟨(r • b.lam) ⊗ₜ[(TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op U)] b.e,
        (evalSection_smul_left 𝒪 L.val (SheafOfModules.unit
          (TensorSheafification.structureSheaf 𝒪 h𝒪)).val (op U) r b.lam b.e).trans
          ((congrArg (r * ·) b.eval_self).trans (mul_one r))⟩
    exact fun r ↦ key r

/-- Restricting a section twice is restricting along the relocalized object. -/
lemma resSection_map {U W : C} (k : W ⟶ U) (V : (Over W)ᵒᵖ) (x : L.val.obj (op U)) :
    resSection V ((L.val.map k.op).hom x) = resSection (op ((Over.map k).obj V.unop)) x := by
  change (L.val.map V.unop.hom.op).hom ((L.val.map k.op).hom x)
    = (L.val.map (k.op ≫ V.unop.hom.op)).hom x
  rw [PresheafOfModules.map_comp_apply]

/-- The components of a restricted section of the dual are the components of the original at the
relocalized objects. -/
lemma dualApp_map {U W : C} (k : W ⟶ U) (lam : (dualSheaf 𝒪 h𝒪 L).val.obj (op U))
    (V : (Over W)ᵒᵖ) (g : L.val.obj (op V.unop.left)) :
    dualApp (((dualSheaf 𝒪 h𝒪 L).val.map k.op).hom lam) V g
      = dualApp lam (op ((Over.map k).obj V.unop)) g := rfl

namespace DualBasisOne

variable {𝒪 h𝒪}

/-- A rank-one dual basis restricts along any morphism of the site. -/
noncomputable def restrict {U : C} (b : DualBasisOne 𝒪 h𝒪 L U) {W : C} (k : W ⟶ U) :
    DualBasisOne 𝒪 h𝒪 L W where
  e := (L.val.map k.op).hom b.e
  lam := ((dualSheaf 𝒪 h𝒪 L).val.map k.op).hom b.lam
  span V g := by
    rw [dualApp_map, resSection_map]
    exact b.span (op ((Over.map k).obj V.unop)) g
  eval_self := by
    have h : dualEval (((dualSheaf 𝒪 h𝒪 L).val.map k.op).hom b.lam)
          ((L.val.map k.op).hom b.e)
        = ((SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
          h𝒪)).val.map k.op).hom
            (dualEval b.lam b.e) :=
      evalSection_naturality 𝒪 L.val
        (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val
          k.op b.lam b.e
    rw [h, b.eval_self]
    change (𝒪.map k.op).hom 1 = 1
    exact (𝒪.map k.op).hom.map_one

end DualBasisOne

/-! ### Local bijectivity of the evaluation pairing

If `L` carries a rank-one dual basis over each member of a family of objects covering the
final object, the pairing is bijective on sections over every object admitting a morphism into
a member of that family, and the sieve of such morphisms is covering. -/

/-- The evaluation pairing is locally injective when `L` has rank-one dual bases on a family
covering the final object. -/
theorem isLocallyInjective_evaluationPresheaf {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (b : ∀ i, DualBasisOne 𝒪 h𝒪 L (X i)) :
    PresheafOfModules.IsLocallyInjective J (evaluationPresheaf 𝒪 h𝒪 L) := by
  constructor
  intro Z x y h
  refine J.superset_covering ?_ (hX Z.unop)
  rintro W p ⟨i, ⟨q⟩⟩
  have hbij := bijective_evaluationPresheaf_app_of_dualBasisOne 𝒪 h𝒪 ((b i).restrict q)
  have hn : ∀ t : ((dualSheaf 𝒪 h𝒪 L).val ⊗ L.val).obj Z,
      ((evaluationPresheaf 𝒪 h𝒪 L).app (op W)).hom
          ((((dualSheaf 𝒪 h𝒪 L).val ⊗ L.val).map p.op).hom t)
        = ((SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
          h𝒪)).val.map p.op).hom
            (((evaluationPresheaf 𝒪 h𝒪 L).app Z).hom t) :=
    fun t ↦ PresheafOfModules.naturality_apply (evaluationPresheaf 𝒪 h𝒪 L) p.op t
  apply hbij.injective
  change ((evaluationPresheaf 𝒪 h𝒪 L).app (op W)).hom
      ((((dualSheaf 𝒪 h𝒪 L).val ⊗ L.val).map p.op).hom x)
    = ((evaluationPresheaf 𝒪 h𝒪 L).app (op W)).hom
      ((((dualSheaf 𝒪 h𝒪 L).val ⊗ L.val).map p.op).hom y)
  rw [hn x, hn y]
  exact congrArg
    (fun z ↦ (((SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)).val.map p.op).hom z)) h

/-- The evaluation pairing is locally surjective when `L` has rank-one dual bases on a family
covering the final object. -/
theorem isLocallySurjective_evaluationPresheaf {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (b : ∀ i, DualBasisOne 𝒪 h𝒪 L (X i)) :
    PresheafOfModules.IsLocallySurjective J (evaluationPresheaf 𝒪 h𝒪 L) := by
  constructor
  intro Z s
  refine J.superset_covering ?_ (hX Z)
  rintro W p ⟨i, ⟨q⟩⟩
  exact (bijective_evaluationPresheaf_app_of_dualBasisOne 𝒪 h𝒪
    ((b i).restrict q)).surjective _

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

/-! ### Invertibility

A sheaf of modules with rank-one dual bases on a covering family is invertible: the evaluation
pairing with its dual is locally bijective, hence inverted by sheafification, which is exactly
the hypothesis of `DCAG.SheafOfModules.isInvertible_of_pairing` (Tag 0B8K). -/

/-- Sheafification inverts the evaluation pairing of `L` with its dual, when `L` has rank-one dual
bases on a family covering the final object. -/
theorem isIso_sheafify_map_evaluationPresheaf {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (b : ∀ i, DualBasisOne 𝒪 h𝒪 L (X i)) :
    IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify 𝒪 h𝒪).map (evaluationPresheaf 𝒪 h𝒪
      L)) := by
  have hI := isLocallyInjective_evaluationPresheaf 𝒪 h𝒪 hX b
  have hS := isLocallySurjective_evaluationPresheaf 𝒪 h𝒪 hX b
  let := hI
  let := hS
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{max u v}
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))]
  exact (J.W_iff _).mp (J.W_of_isLocallyBijective
    ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪).obj).map
      (evaluationPresheaf 𝒪 h𝒪 L)))

/-- A sheaf of modules with rank-one dual bases on a covering family is invertible. -/
theorem isInvertible_of_dualBasisOne {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (b : ∀ i, DualBasisOne 𝒪 h𝒪 L (X i)) : IsInvertible 𝒪 h𝒪 L := by
  have hev : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify 𝒪 h𝒪).map
    (evaluationPresheaf 𝒪 h𝒪 L)) :=
    isIso_sheafify_map_evaluationPresheaf 𝒪 h𝒪 hX b
  have hbr : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify 𝒪 h𝒪).map
      (braidingVal 𝒪 h𝒪 L (dualSheaf 𝒪 h𝒪 L)).inv) := inferInstance
  exact isInvertible_of_pairing L (dualSheaf 𝒪 h𝒪 L) (evaluationPresheaf 𝒪 h𝒪 L)
    ((braidingVal 𝒪 h𝒪 L (dualSheaf 𝒪 h𝒪 L)).inv ≫ evaluationPresheaf 𝒪 h𝒪 L) hev
    (isIso_sheafify_map_comp 𝒪 h𝒪 _ _ hbr hev)

section TensorSheaf

variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

/-- The evaluation pairing of sheaves of modules, `F^∨ ⊗_𝒪 F ⟶ 𝒪`. -/
@[stacks 0FNV "evaluation", stacks 0FNY "the evaluation map `ε : ℱ^∨ ⊗ ℱ ⟶ 𝒪`"]
noncomputable def evaluation
    (F : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v, max u v, max u v}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp J 𝒪
        (forget₂ CommRingCat RingCat) h𝒪⟩).obj (dualSheaf 𝒪 h𝒪 F)).obj F ⟶
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) :=
  ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp J 𝒪
    (forget₂ CommRingCat RingCat) h𝒪⟩).homEquiv
    ((PresheafOfModules.tensorObj (O := 𝒪) ((dualSheaf 𝒪 h𝒪 F).val) (F.val)))
    (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))).symm
      (evaluationPresheaf 𝒪 h𝒪 F)

end TensorSheaf

end Sheafification

end Sheaf

end DCAG.SheafOfModules

end
