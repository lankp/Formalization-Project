/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/IdealSubsheafLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.AdicQuotientModuleTower

/-!
# Local membership in a submodule of a sheaf of modules

Let `(C, J)` be a site, `M` a sheaf of modules over a sheaf of rings on it, and `N` a submodule
of the underlying presheaf of modules of `M`. The smallest submodule of `M` with local membership
containing `N` has an explicit description: a section lies in it exactly when it lies in `N`
locally, that is, after restriction along every arrow of some covering sieve. This file proves
that description and uses it to compare the product of a sheaf of ideals with a power of itself
to the next power.

## Main definitions

* `DCAG.PresheafOfModules.Submodule.sheafify`: the objectwise submodule of the sections lying
  in a given objectwise submodule locally.
* `DCAG.SheafOfModules.Submodule.sheafify`: the same submodule of a sheaf of modules, whose
  membership condition is local.

## Main results

* `DCAG.SheafOfModules.sheafifySubmodule_eq_sheafify` and
  `DCAG.SheafOfModules.mem_sheafifySubmodule_iff`: the smallest submodule with local membership
  containing an objectwise submodule consists of the sections lying in that objectwise submodule
  locally, so a section belongs to it exactly when it restricts into the objectwise submodule
  along every arrow of some covering sieve.

## Implementation notes

The objectwise closure is Mathlib's `CategoryTheory.Subfunctor.sheafify` of the underlying
subpresheaf of types; the content of the definition is that the result is again
submodule-valued, which holds because two covering sieves have a covering intersection and
because the restriction maps are semilinear. Its membership condition is local by
`CategoryTheory.Subfunctor.sheafify_sheafify`, so it is a submodule of the sheaf of modules, and
it is sandwiched between the objectwise submodule and every submodule with local membership
containing it; that identifies it with the infimum defining the closure.

The inclusion `I · Iⁿ ⊆ Iⁿ⁺¹` is not objectwise: a section of `Iⁿ` is only locally an `n`-fold
product of sections of `I`, so multiplying it by a section of `I` gives a section that is only
locally an `n+1`-fold product. The local description of the closure is exactly what is needed to
conclude.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u v

namespace DCAG.PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {M : PresheafOfModules.{w} R} {J : GrothendieckTopology C}

/-- The objectwise closure of a submodule of a presheaf of modules: over every object, the
sections which lie in the submodule after restriction along every arrow of some covering sieve.

This is Mathlib's `CategoryTheory.Subfunctor.sheafify` of the underlying subpresheaf of types,
and the content of the definition is that it is again submodule-valued. -/
def sheafify (N : M.Submodule) (J : GrothendieckTopology C) : M.Submodule where
  obj X :=
    { carrier := (N.toSubfunctor.sheafify J).obj X
      add_mem' := by
        intro x y hx hy
        refine J.superset_covering ?_ (J.intersection_covering hx hy)
        rintro V g ⟨hg₁, hg₂⟩
        change M.map g.op (x + y) ∈ N.obj (op V)
        rw [map_add]
        exact add_mem hg₁ hg₂
      zero_mem' := by
        refine J.superset_covering ?_ (J.top_mem _)
        intro V g _
        change M.map g.op 0 ∈ N.obj (op V)
        rw [map_zero]
        exact zero_mem _
      smul_mem' := by
        intro a x hx
        refine J.superset_covering ?_ hx
        intro V g hg
        change M.map g.op (a • x) ∈ N.obj (op V)
        rw [M.map_smul]
        exact (N.obj (op V)).smul_mem _ hg }
  map i _ hx := (N.toSubfunctor.sheafify J).map i hx

/-- A section lies in the objectwise closure of a submodule exactly when it restricts into the
submodule along every arrow of some covering sieve. -/
theorem mem_sheafify_iff {N : M.Submodule} {X : Cᵒᵖ} {x : M.obj X} :
    x ∈ (sheafify N J).obj X ↔
      ∃ S : Sieve X.unop, S ∈ J X.unop ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.map f.op x ∈ N.obj (op Y) := by
  refine ⟨fun hx => ⟨N.toSubfunctor.sieveOfSection x, hx, fun _ _ hf => hf⟩, ?_⟩
  rintro ⟨S, hS, hx⟩
  exact J.superset_covering (fun _ f hf => hx f hf) hS

/-- A submodule of a presheaf of modules is contained in its objectwise closure. -/
theorem le_sheafify (N : M.Submodule) : N ≤ sheafify N J :=
  N.toSubfunctor.le_sheafify J

end DCAG.PresheafOfModules.Submodule

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{w} R}

/-- The presheaf of types underlying a sheaf of modules satisfies the sheaf condition for
type-valued presheaves. -/
theorem isSheaf_forget (M : SheafOfModules.{w} R) :
    Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{w}) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf

/-- A section of a submodule with local membership is already a section of it as soon as it
restricts into a smaller objectwise submodule along every arrow of a covering sieve. -/
theorem mem_of_sieveOfSection_mem (P : M.Submodule) {N : M.val.Submodule}
    (h : N ≤ P.toSubmodule) {X : Cᵒᵖ} {x : M.val.obj X}
    (hx : N.toSubfunctor.sieveOfSection x ∈ J X.unop) : x ∈ P.obj X :=
  P.isSheaf x (J.superset_covering (fun _ _ hf => h _ hf) hx)

/-- The closure of an objectwise submodule of a sheaf of modules: the sections lying in it
locally. Membership is local, since a section lying locally in a submodule lies locally in the
sections lying locally in it. -/
def Submodule.sheafify (N : M.val.Submodule) : M.Submodule where
  toSubmodule := DCAG.PresheafOfModules.Submodule.sheafify N J
  isSheaf _ _ hs := (N.toSubfunctor.sheafify_sheafify (isSheaf_forget M)).le _ hs

/-- The objectwise submodule underlying the closure of `N` consists of the sections lying in `N`
locally. -/
@[simp]
theorem Submodule.sheafify_toSubmodule (N : M.val.Submodule) :
    (Submodule.sheafify (M := M) N).toSubmodule =
      DCAG.PresheafOfModules.Submodule.sheafify N J :=
  rfl

/-- **The smallest submodule with local membership containing an objectwise submodule consists of
the sections lying in that objectwise submodule locally.** -/
theorem sheafifySubmodule_eq_sheafify (N : M.val.Submodule) :
    sheafifySubmodule N = Submodule.sheafify N :=
  le_antisymm (sheafifySubmodule_le (DCAG.PresheafOfModules.Submodule.le_sheafify N))
    (_root_.SheafOfModules.Submodule.le_iff.2 fun _ _ hx =>
      mem_of_sieveOfSection_mem _ (le_sheafifySubmodule N) hx)

/-- **Local membership characterizes the closure of an objectwise submodule.** A section of a
sheaf of modules lies in the smallest submodule with local membership containing an objectwise
submodule `N` exactly when it restricts into `N` along every arrow of some covering sieve. -/
theorem mem_sheafifySubmodule_iff {N : M.val.Submodule} {X : Cᵒᵖ} {x : M.val.obj X} :
    x ∈ (sheafifySubmodule N).obj X ↔
      ∃ S : Sieve X.unop, S ∈ J X.unop ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y) := by
  rw [sheafifySubmodule_eq_sheafify]
  exact DCAG.PresheafOfModules.Submodule.mem_sheafify_iff

/-- A section restricting into an objectwise submodule along every arrow of a covering sieve lies
in the smallest submodule with local membership containing it. -/
theorem mem_sheafifySubmodule_of_mem {N : M.val.Submodule} {X : Cᵒᵖ} {x : M.val.obj X}
    {S : Sieve X.unop} (hS : S ∈ J X.unop)
    (hx : ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y)) :
    x ∈ (sheafifySubmodule N).obj X :=
  mem_sheafifySubmodule_iff.2 ⟨S, hS, hx⟩

/-- A section of the closure of an objectwise submodule restricts into that objectwise submodule
along every arrow of some covering sieve. -/
theorem exists_sieve_of_mem_sheafifySubmodule {N : M.val.Submodule} {X : Cᵒᵖ}
    {x : M.val.obj X} (hx : x ∈ (sheafifySubmodule N).obj X) :
    ∃ S : Sieve X.unop, S ∈ J X.unop ∧
      ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y) :=
  mem_sheafifySubmodule_iff.1 hx

/-- The inclusion of a submodule of a sheaf of modules into a larger one is the composite of the
inclusions through an intermediate submodule. -/
@[reassoc]
theorem Submodule.homOfLE_comp_homOfLE {N₁ N₂ N₃ : M.Submodule} (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃) :
    Submodule.homOfLE h₁₂ ≫ Submodule.homOfLE h₂₃ = Submodule.homOfLE (h₁₂.trans h₂₃) :=
  rfl

end DCAG.SheafOfModules

end
