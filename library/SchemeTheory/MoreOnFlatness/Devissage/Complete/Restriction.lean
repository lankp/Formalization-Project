/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Restricting a one-step dévissage to standard opens

Given a one-step dévissage of `F/X/S` at `x` and standard opens of the four schemes which
contain the four distinguished points, are compatible with the three morphisms, and whose
smooth part surjects onto the base part, the canonical restrictions of all the data form
again a one-step dévissage at `x`: a standard shrinking in the sense of Stacks 05H9. Such
opens exist with a prescribed standard open of the smooth scheme, provided one is allowed to
shrink the base, and then the closed part can be taken cartesian over the smooth and the
source parts.

## Main definitions

* `AlgebraicGeometry.OneStepDevissageAt.standardShrinkingOfOpens`: the standard shrinking
  attached to a compatible choice of standard opens.

## Main results

* `AlgebraicGeometry.OneStepDevissageAt.exists_standardShrinking_cartesian_of_basicOpen`: a
  prescribed standard open of the smooth scheme is realized, after shrinking the base, by a
  standard shrinking whose closed part is cartesian over both the smooth and the source part.

## Implementation notes

The base open is shrunk to a basic open inside the image of the prescribed open of the smooth
scheme, which is open because a smooth morphism is open; that is what makes the restricted
structure morphism surjective, hence its fibres nonempty, hence of the same dimension as the
fibres of the original one by Stacks 0A21.

The dimension conditions are checked through explicit homeomorphisms: the support of the
module on a fibre is homeomorphic to the set of points of the source lying over the base
point and in the support, and restricting to an open subscheme intersects that set with the
open. The local dimension at a point is unchanged by an open embedding, and the total
dimension is unchanged because the point realizing the maximum is in the open.

## References

* [Stacks Project, Tag 05H9](https://stacks.math.columbia.edu/tag/05H9)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 030E](https://stacks.math.columbia.edu/tag/030E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Restriction of morphisms and modules to opens -/

section ResLE

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A surjective restriction of a morphism with geometrically irreducible fibres again has
geometrically irreducible fibres. -/
lemma geometricallyIrreducible_resLE [GeometricallyIrreducible f] (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) [Surjective (f.resLE V U hUV)] :
    GeometricallyIrreducible (f.resLE V U hUV) := by
  have : GeometricallyIrreducible (f ∣_ V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_morphismRestrict f V).flip inferInstance
  have : Surjective (X.homOfLE hUV ≫ f ∣_ V) := ‹Surjective (f.resLE V U hUV)›
  change GeometricallyIrreducible (X.homOfLE hUV ≫ f ∣_ V)
  infer_instance

end ResLE

section Restrict

variable {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)

/-- The support of the restriction of a module of finite type to an open is the part of its
support lying in that open. -/
lemma supp_restrict [F.IsFiniteType] :
    SheafOfModules.supp (F.restrict U.ι) = U.ι ⁻¹' SheafOfModules.supp F := by
  ext p
  rw [SheafOfModules.mem_supp_iff_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F) p, DCAG.Modules.supp_pullback]

end Restrict

/-! ### Fibres, supports and dimension under restriction -/

/-- The support of the module on a fibre is the set of points of the source lying over the
base point and in the support of the module. -/
def fiberSupportHomeo {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsFiniteType]
    (s : S) :
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) ≃ₜ
      {p : X // f p = s ∧ p ∈ SheafOfModules.supp F} where
  toFun p := ⟨f.fiberι s p, (f.fiberHomeo s p).property, by
    simpa only [DCAG.Modules.supp_pullback, Set.mem_preimage] using p.property⟩
  invFun p := ⟨(f.fiberHomeo s).symm ⟨p, p.property.1⟩, by
    rw [DCAG.Modules.supp_pullback]
    simpa using p.property.2⟩
  left_inv p := Subtype.ext ((f.fiberHomeo s).symm_apply_apply p.val)
  right_inv p := Subtype.ext (f.fiberι_fiberHomeo_symm s _)
  continuous_toFun := ((f.fiberι s).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((f.fiberHomeo s).symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The two descriptions of the points of a restricted fibre lying in the support agree. -/
def restrictedSupportHomeo {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsFiniteType]
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) [(F.restrict U.ι).IsFiniteType] (s : V) :
    {p : U.toScheme // f.resLE V U hUV p = s ∧
        p ∈ SheafOfModules.supp (F.restrict U.ι)} ≃ₜ
      {p : U.toScheme // f p.val = s.val ∧ p.val ∈ SheafOfModules.supp F} :=
  Homeomorph.setCongr (by
    ext p
    change ((f.resLE V U hUV) p = s ∧ p ∈ SheafOfModules.supp (F.restrict U.ι)) ↔
      (f p.val = s.val ∧ p.val ∈ SheafOfModules.supp F)
    rw [supp_restrict F U]
    exact ⟨fun h ↦
        ⟨(Scheme.Hom.coe_resLE_apply f hUV p).symm.trans (congrArg Subtype.val h.1), h.2⟩,
      fun h ↦ ⟨Subtype.ext ((Scheme.Hom.coe_resLE_apply f hUV p).trans h.1), h.2⟩⟩)

/-- The points of a restricted fibre are the points of the original fibre lying in the open
subscheme. -/
def restrictedFiberHomeo {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    (f.resLE V U hUV).fiber s ≃ₜ {p : f.fiber s.val // f.fiberι s.val p ∈ U} where
  toFun p := ⟨(f.fiberHomeo s.val).symm
    ⟨((f.resLE V U hUV).fiberι s p).val, by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (Scheme.Hom.coe_resLE_apply f hUV ((f.resLE V U hUV).fiberι s p)).symm.trans
        (congrArg Subtype.val ((f.resLE V U hUV).fiberHomeo s p).property)⟩, by
    simpa only [Scheme.Hom.fiberι_fiberHomeo_symm] using
      ((f.resLE V U hUV).fiberι s p).2⟩
  invFun p := ((f.resLE V U hUV).fiberHomeo s).symm
    ⟨⟨f.fiberι s.val p, p.property⟩, by
      apply Subtype.ext
      simpa only [Scheme.Hom.coe_resLE_apply, Scheme.Hom.fiberHomeo_apply, Set.mem_preimage,
        Set.mem_singleton_iff] using (f.fiberHomeo s.val p).property⟩
  left_inv p := by
    apply ((f.resLE V U hUV).fiberι s).isEmbedding.injective
    simp only [Scheme.Hom.fiberι_fiberHomeo_symm]
    rfl
  right_inv p := by
    apply Subtype.ext
    apply (f.fiberι s.val).isEmbedding.injective
    simp only [Scheme.Hom.fiberι_fiberHomeo_symm]
  continuous_toFun := Continuous.subtype_mk ((f.fiberHomeo s.val).symm.continuous.comp
    ((continuous_subtype_val.comp ((f.resLE V U hUV).fiberι s).continuous).subtype_mk _)) _
  continuous_invFun := ((f.resLE V U hUV).fiberHomeo s).symm.continuous.comp
    ((((f.fiberι s.val).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)

end AlgebraicGeometry

end
