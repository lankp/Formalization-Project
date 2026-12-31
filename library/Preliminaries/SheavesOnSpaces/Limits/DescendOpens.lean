/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/DescendOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Preliminaries.SheavesOnSpaces.Limits.GermPullback

/-!
# Glueing sections of a sheaf of sets by their germs

## Main results

* `SpectralSheafSystem.exists_section_of_germ_agree`: sections on the members of a covering that
  have the same germs at all common points come from a section on the whole.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open AlgebraicGeometry

universe w

namespace SpectralSheafSystem

/-- Two germs at one point are equal if they are equal in the total space of germs. -/
lemma germs_snd_eq {Y : TopCat.{w}} {𝒢 : Y.Presheaf (Type w)} {y : Y} {ξ ζ : 𝒢.stalk y}
    (h : (⟨y, ξ⟩ : GermPullback.Germs 𝒢) = ⟨y, ζ⟩) : ξ = ζ :=
  eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2

/-- Let `s l` be sections of a sheaf on the members `A l` of a covering of `U`. If they have the
same germs at all common points, then there is a section over `U` with these germs. -/
lemma exists_section_of_germ_agree {Y : TopCat.{w}} (𝒢 : Y.Sheaf (Type w)) (U : Opens Y)
    {ι : Type w} (A : ι → Opens Y) (hA : ∀ l, A l ≤ U) (hcov : ∀ x ∈ U, ∃ l, x ∈ A l)
    (s : ∀ l, 𝒢.presheaf.obj (op (A l)))
    (hagree : ∀ (l l' : ι) (x : Y) (hx : x ∈ A l) (hx' : x ∈ A l'),
      𝒢.presheaf.germ (A l) x hx (s l) = 𝒢.presheaf.germ (A l') x hx' (s l')) :
    ∃ t : 𝒢.presheaf.obj (op U), ∀ (l : ι) (x : Y) (hx : x ∈ A l) (hxU : x ∈ U),
      𝒢.presheaf.germ U x hxU t = 𝒢.presheaf.germ (A l) x hx (s l) := by
  have hcompat : Presheaf.IsCompatible 𝒢.presheaf A s := by
    intro l l'
    refine Presheaf.section_ext 𝒢 (A l ⊓ A l') _ _ fun x hx ↦ ?_
    rw [𝒢.presheaf.germ_res_apply, 𝒢.presheaf.germ_res_apply]
    exact hagree l l' x hx.1 hx.2
  obtain ⟨t, ht, -⟩ := 𝒢.existsUnique_gluing' A U (fun l ↦ homOfLE (hA l))
    (fun x hx ↦ Opens.mem_iSup.mpr (hcov x hx)) s hcompat
  refine ⟨t, fun l x hx hxU ↦ ?_⟩
  rw [← ht l]
  exact (𝒢.presheaf.germ_res_apply (homOfLE (hA l)) x hx t).symm

end SpectralSheafSystem
