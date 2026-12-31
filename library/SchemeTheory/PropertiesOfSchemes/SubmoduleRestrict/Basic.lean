/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleRestrict/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of a submodule along an open immersion

## Main definitions

* `DCAG.AlgebraicGeometry.SubmoduleRestrict.restrictTo`: for an open immersion `f : Y ⟶ X` and a
  submodule `N` of `F`, the submodule of `F.restrict f` whose sections over `V` are those of `N`
  over `f ''ᵁ V`

## Main results

* `DCAG.AlgebraicGeometry.SubmoduleRestrict.mem_restrictTo`
* `DCAG.AlgebraicGeometry.SubmoduleRestrict.restrictTo_toSheafOfModules`: its module is the
  restriction of that of `N`, by definition.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmoduleRestrict

variable {Y X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {F : X.Modules}

/-- The sections of `F.restrict f` over `V` that lie in `N` over `f ''ᵁ V`, as a submodule. -/
def restrictToObj (N : F.Submodule) (V : Y.Opensᵒᵖ) :
    Submodule ↑(Y.ringCatSheaf.obj.obj V) ↑((F.restrict f).val.obj V) where
  carrier := {x | x ∈ N.obj (op (f ''ᵁ V.unop))}
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' c x hx := by
    have h := Scheme.Modules.smul_restrictAppIso_hom_apply f F V.unop c x
    exact h ▸ Submodule.smul_mem _ _ hx

/-- The submodules `restrictToObj f N V` as a submodule of the presheaf of modules. -/
def preRestrictTo (N : F.Submodule) : (F.restrict f).val.Submodule where
  obj V := restrictToObj f N V
  map {V V'} g := by
    rintro s hs
    exact N.map_mem (f.opensFunctor.map g.unop).op hs

/-- The restriction of a submodule along an open immersion: its sections over `V` are those of `N`
over `f ''ᵁ V`. -/
def restrictTo (N : F.Submodule) : (F.restrict f).Submodule where
  toSubmodule := preRestrictTo f N
  isSheaf := by
    intro V s hs
    refine N.isSheaf s fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨V', g, hg, hxV'⟩ := hs x hx
    exact ⟨f ''ᵁ V', homOfLE (f.image_mono g.le), hg, ⟨x, hxV', rfl⟩⟩

/-- A section lies in `restrictTo f N` if and only if its image under `restrictAppIso` lies in
`N`. -/
theorem mem_restrictTo_iff (N : F.Submodule) {V : Y.Opens} (x : Γ(F.restrict f, V)) :
    x ∈ (restrictTo f N).obj (op V) ↔
      (F.restrictAppIso f V).hom x ∈ N.obj (op (f ''ᵁ V)) :=
  Iff.rfl

/-- A section over `V` lies in `restrictTo f N` if and only if it lies in `N` as a section over
`f ''ᵁ V`. -/
theorem mem_restrictTo (N : F.Submodule) {V : Y.Opens} (x : Γ(F.restrict f, V)) :
    x ∈ (restrictTo f N).obj (op V) ↔ x ∈ N.obj (op (f ''ᵁ V)) :=
  Iff.rfl

/-- The module of `restrictTo f N` is the restriction of the module of `N`. -/
theorem restrictTo_toSheafOfModules (N : F.Submodule) :
    (restrictTo f N).toSheafOfModules =
      Scheme.Modules.restrict (N.toSheafOfModules : X.Modules) f :=
  rfl

end DCAG.AlgebraicGeometry.SubmoduleRestrict
