/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.Varieties.RegularForms.Defs
import SchemeTheory.Varieties.RegularForms

/-!
# The map on function fields of a dominant morphism over a field
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)

/-- The homomorphisms from `k` to the local rings are compatible with a morphism over `k`. -/
theorem stalkMap_comp_algebraMap (z : Z') :
    letI := algebraStalkOfField k f (g z)
    letI := algebraStalkOfField k (g ≫ f) z
    (g.stalkMap z).hom.comp (algebraMap k (Z.presheaf.stalk (g z))) =
      algebraMap k (Z'.presheaf.stalk z) := by
  have h : fieldToStalk f (g z) ≫ g.stalkMap z = fieldToStalk (g ≫ f) z := by
    simp only [fieldToStalk, Category.assoc, Scheme.Hom.comp_appTop]
    exact congrArg (_ ≫ f.appTop ≫ ·) (Scheme.Hom.germ_stalkMap g ⊤ z trivial)
  exact congrArg CommRingCat.Hom.hom h

variable [IsIntegral Z] [IsIntegral Z']

/-- The map on function fields is compatible with the maps on local rings. -/
theorem functionFieldMap_algebraMap [IsDominant g] (z : Z') (r : Z.presheaf.stalk (g z)) :
    g.functionFieldMap (algebraMap (Z.presheaf.stalk (g z)) Z.functionField r) =
      algebraMap (Z'.presheaf.stalk z) Z'.functionField (g.stalkMap z r) := by
  have h : Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes trivial) ≫
      g.functionFieldMap = g.stalkMap z ≫
        Z'.presheaf.stalkSpecializes ((genericPoint_spec Z').specializes trivial) := by
    rw [Scheme.Hom.functionFieldMap, TopCat.Presheaf.stalkSpecializes_comp_assoc,
      Scheme.Hom.stalkSpecializes_stalkMap]
  exact congr($h r)

/-- The map on function fields induced by a dominant morphism over `k` is `k`-linear. -/
theorem isScalarTower_functionFieldMap [IsDominant g] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
    IsScalarTower k Z.functionField Z'.functionField := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  let := algebraStalkOfField k f (g (genericPoint Z'))
  have := isScalarTower_algebraStalkOfField k f (g (genericPoint Z'))
  refine .of_algebraMap_eq fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply k (Z.presheaf.stalk (g (genericPoint Z'))) Z.functionField]
  refine .trans ?_ (functionFieldMap_algebraMap g (genericPoint Z') _).symm
  refine (congr($(stalkMap_comp_algebraMap k f g (genericPoint Z')) c)).symm.trans ?_
  exact congr($(Z'.presheaf.stalkSpecializes_refl (genericPoint Z')) _).symm

end AlgebraicGeometry.Scheme
