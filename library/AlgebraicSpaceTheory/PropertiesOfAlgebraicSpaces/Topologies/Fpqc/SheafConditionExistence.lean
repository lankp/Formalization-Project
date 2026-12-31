/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/SheafConditionExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafCondition
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# The fpqc sheaf condition from a section over an fppf covering

Let $F$ be an algebraic space over $S$ and let $R$ be an fpqc covering of an object $X$ of the big
fppf category over $S$. A section of $F$ over an fppf covering $W → X$ that agrees with a compatible
family on $R$ over every object with maps to $W$ and to a member of $R$ descends to a section over
$X$ that restricts to the family.

## Main results

* `AlgebraicGeometry.IsAlgebraicSpace.map_eq_map_of_compatible_section`: such a section over $W$
  satisfies the glueing condition.
* `AlgebraicGeometry.IsAlgebraicSpace.isAmalgamation_of_compatible_section`: a section over $X$ that
  restricts to it restricts to the family.
* `AlgebraicGeometry.IsAlgebraicSpace.isSheafFor_fpqc_of_exists_compatible_section`: the sheaf
  condition for $R$ follows from the existence of such sections.

## References

* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

namespace IsAlgebraicSpace

/-- Let $F$ be an algebraic space and let $a$ be a section of $F$ over $W$ that agrees with a
family of sections on an fpqc covering of $X$. Two morphisms to $W$ with equal composites to $X$
give equal restrictions of $a$. -/
theorem map_eq_map_of_compatible_section (hF : IsAlgebraicSpace B S hS F)
    {X W : BigFppfOver B S hS} {R : Presieve X}
    (hR : R ∈ Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) X)
    {x : Presieve.FamilyOfElements F R} {w : W ⟶ X} {a : F.obj (op W)}
    (ha : ∀ ⦃Y Z : BigFppfOver B S hS⦄ (u : Y ⟶ W) (f : Z ⟶ X) (hf : R f) (v : Y ⟶ Z),
      u ≫ w = v ≫ f → F.map u.op a = F.map v.op (x f hf))
    {Z : BigFppfOver B S hS} (p₁ p₂ : Z ⟶ W) (hp : p₁ ≫ w = p₂ ≫ w) :
    F.map p₁.op a = F.map p₂.op a := by
  have hbc : R.pullbackArrows (p₁ ≫ w) ∈
      Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) Z :=
    Precoverage.pullbackArrows_mem _ hR
  refine (hF.isSeparatedFor_fpqc hbc).ext ?_
  rintro P g ⟨Zf, f, hf⟩
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    ha (pullback.snd f (p₁ ≫ w) ≫ p₁) f hf (pullback.fst f (p₁ ≫ w))
      (by rw [Category.assoc]; exact pullback.condition.symm),
    ha (pullback.snd f (p₁ ≫ w) ≫ p₂) f hf (pullback.fst f (p₁ ≫ w))
      (by rw [Category.assoc, ← hp]; exact pullback.condition.symm)]

/-- Let $F$ be a sheaf on the big fppf site of $S$ and let $w : W → X$ generate a covering
sieve. A section of $F$ over $X$ whose restriction to $W$ agrees with a family of sections on a
presieve $R$ of $X$ restricts to the family. -/
theorem isAmalgamation_of_compatible_section
    (hFsheaf : Presieve.IsSheaf (BigFppfOver.topology B S hS) F)
    {X W : BigFppfOver B S hS} {R : Presieve X} {x : Presieve.FamilyOfElements F R} {w : W ⟶ X}
    (hw : Sieve.generate (Presieve.singleton w) ∈ BigFppfOver.topology B S hS X)
    {a : F.obj (op W)}
    (ha : ∀ ⦃Y Z : BigFppfOver B S hS⦄ (u : Y ⟶ W) (f : Z ⟶ X) (hf : R f) (v : Y ⟶ Z),
      u ≫ w = v ≫ f → F.map u.op a = F.map v.op (x f hf))
    {t : F.obj (op X)} (ht : F.map w.op t = a) :
    x.IsAmalgamation t := by
  intro Z f hf
  refine (hFsheaf _ ((BigFppfOver.topology B S hS).pullback_stable f hw)).isSeparatedFor.ext ?_
  rintro Y g ⟨W', u, w', ⟨⟩, hfac⟩
  rw [← Functor.map_comp_apply, ← op_comp, ← hfac, op_comp, Functor.map_comp_apply, ht]
  exact ha u f hf g hfac

/-- An algebraic space over $S$ satisfies the sheaf condition for an fpqc covering $R$ of $X$ if
for every compatible family on $R$ there are a morphism $W → X$ that generates a covering sieve of
the fppf topology and a section over $W$ that agrees with the family. -/
theorem isSheafFor_fpqc_of_exists_compatible_section (hF : IsAlgebraicSpace B S hS F)
    {X : BigFppfOver B S hS} {R : Presieve X}
    (hR : R ∈ Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) X)
    (h : ∀ x : Presieve.FamilyOfElements F R, x.Compatible →
      ∃ (W : BigFppfOver B S hS) (w : W ⟶ X),
        Sieve.generate (Presieve.singleton w) ∈ BigFppfOver.topology B S hS X ∧
        ∃ a : F.obj (op W),
          ∀ ⦃Y Z : BigFppfOver B S hS⦄ (u : Y ⟶ W) (f : Z ⟶ X) (hf : R f) (v : Y ⟶ Z),
            u ≫ w = v ≫ f → F.map u.op a = F.map v.op (x f hf)) :
    Presieve.IsSheafFor F R := by
  have hFsheaf : Presieve.IsSheaf (BigFppfOver.topology B S hS) F :=
    (isSheaf_iff_isSheaf_of_type _ _).mp hF.isSheaf
  refine (hF.isSeparatedFor_fpqc hR).isSheafFor fun x hx ↦ ?_
  obtain ⟨W, w, hw, a, ha⟩ := h x hx
  have hsheafW : Presieve.IsSheafFor F (Presieve.singleton w) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hFsheaf _ hw)
  obtain ⟨t, ht, -⟩ := Presieve.isSheafFor_singleton.mp hsheafW a
    fun p₁ p₂ hp ↦ hF.map_eq_map_of_compatible_section hR ha p₁ p₂ hp
  exact ⟨t, isAmalgamation_of_compatible_section hFsheaf hw ha ht⟩

end IsAlgebraicSpace

end AlgebraicGeometry

end
