/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/IdealAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections annihilated by an ideal sheaf

An ideal sheaf on a scheme `X` is given by a module `I` and a monomorphism `i : I ⟶ 𝒪_X`.

## Main definitions

* `AlgebraicGeometry.annihilatorSubsheaf`: the submodule of a module `F` of the sections annihilated
  by `I` ([Stacks, Tag 01PP]).
* `AlgebraicGeometry.locallyAnnihilatedSubmodule`: the submodule of the sections all of whose
  restrictions are annihilated by the sections of `I`.

## Main results

* `AlgebraicGeometry.mem_annihilatorSubsheaf_iff`: the two agree ([Stacks, Tag 01PO]).

## References

* [Stacks Project, Tag 01PO](https://stacks.math.columbia.edu/tag/01PO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I F : X.Modules) (i : I ⟶ SheafOfModules.unit X.ringCatSheaf)

/-- The sections of `F` all of whose restrictions are annihilated by the sections of `I`, as a
submodule of the presheaf of modules of `F`. -/
noncomputable def locallyAnnihilatedPresheafSubmodule : F.val.Submodule where
  obj U :=
    { carrier := {s | ∀ (V : X.Opens) (f : V ⟶ unop U) (r : Γ(I, V)),
        (show Γ(X, V) from i.app V r) • F.presheaf.map f.op s = 0}
      zero_mem' := by
        intro V f r
        change (show Γ(X, V) from i.app V r) • F.presheaf.map f.op 0 = 0
        rw [map_zero, smul_zero]
      add_mem' := by
        intro s t hs ht V f r
        change (show Γ(X, V) from i.app V r) • F.presheaf.map f.op (s + t) = 0
        rw [show F.presheaf.map f.op (s + t) =
          F.presheaf.map f.op s + F.presheaf.map f.op t from map_add _ _ _,
          smul_add, hs V f r, ht V f r, add_zero]
      smul_mem' := by
        intro a s hs V f r
        refine Eq.trans (congrArg (fun z ↦ (show Γ(X, V) from i.app V r) • z)
          (Scheme.Modules.map_smul (M := F) f (show Γ(X, unop U) from a) s)) ?_
        rw [smul_comm, hs V f r, smul_zero] }
  map := by
    intro U V f s hs W g r
    change (show Γ(X, W) from i.app W r) •
      F.presheaf.map g.op (F.presheaf.map f s) = 0
    have h := hs W (g ≫ f.unop) r
    rwa [show (g ≫ f.unop).op = f ≫ g.op by simp,
      F.presheaf.map_comp_apply f g.op s] at h

/-- The submodule of `F` of the sections all of whose restrictions are annihilated by the sections
of `I`. -/
noncomputable def locallyAnnihilatedSubmodule : F.Submodule where
  toSubmodule := locallyAnnihilatedPresheafSubmodule I F i
  isSheaf := by
    intro U s hs V f r
    have hsep := (Presheaf.IsSheaf.isSeparated (Scheme.Modules.isSheaf F)) V
      (((locallyAnnihilatedPresheafSubmodule I F i).toSubfunctor.sieveOfSection s).pullback f)
      ((Opens.grothendieckTopology (X : TopCat)).pullback_stable f (by simpa using hs))
    apply hsep
    intro W g hg
    have hz := (show F.presheaf.map (g ≫ f).op s ∈
      (locallyAnnihilatedPresheafSubmodule I F i).obj (op W) from hg) W (𝟙 W)
      (I.presheaf.map g.op r)
    have hid : F.presheaf.map (𝟙 W).op (F.presheaf.map (g ≫ f).op s) =
        F.presheaf.map (g ≫ f).op s := by simp
    have hcomp : F.presheaf.map (g ≫ f).op s =
        F.presheaf.map g.op (F.presheaf.map f.op s) := F.presheaf.map_comp_apply f.op g.op s
    have hnat : (show Γ(X, W) from i.app W (I.presheaf.map g.op r)) =
        X.presheaf.map g.op (show Γ(X, V) from i.app V r) :=
      PresheafOfModules.naturality_apply i.val g.op r
    have hz' : (show Γ(X, W) from i.app W (I.presheaf.map g.op r)) •
        F.presheaf.map g.op (F.presheaf.map f.op s) = 0 := by
      rw [← hcomp, ← hid]
      exact hz
    calc F.presheaf.map g.op ((show Γ(X, V) from i.app V r) • F.presheaf.map f.op s)
        = X.presheaf.map g.op (show Γ(X, V) from i.app V r) •
            F.presheaf.map g.op (F.presheaf.map f.op s) :=
          Scheme.Modules.map_smul (M := F) g _ _
      _ = (show Γ(X, W) from i.app W (I.presheaf.map g.op r)) •
            F.presheaf.map g.op (F.presheaf.map f.op s) := by rw [hnat]
      _ = 0 := hz'
      _ = F.presheaf.map g.op 0 := (map_zero _).symm

/-- The submodule of `F` of the sections annihilated by the ideal sheaf `I`: the largest one whose
sections over an open are annihilated by the sections of `I` over it ([Stacks, Tag 01PP]). -/
@[stacks 01PP "the subsheaf of sections annihilated by I"]
noncomputable def annihilatorSubsheaf [Mono i] : F.Submodule :=
  letI : CompleteLattice F.Submodule := SheafOfModules.Submodule.instCompleteLattice
  sSup { N | ∀ (U : X.Opens) (s : Γ(F, U)),
      s ∈ N.toSubmodule.obj (op U) → ∀ r : Γ(I, U),
        (show Γ(X, U) from i.app U r) • s = 0 }

/-- A section of `F` lies in the annihilator of `I` if and only if its restriction to every smaller
open is annihilated by the sections of `I` over it ([Stacks, Tag 01PO]). -/
@[stacks 01PO "the subsheaf"]
lemma mem_annihilatorSubsheaf_iff [Mono i] (U : X.Opens) (s : Γ(F, U)) :
    s ∈ (annihilatorSubsheaf I F i).toSubmodule.obj (op U) ↔
      ∀ (V : X.Opens) (f : V ⟶ U) (r : Γ(I, V)),
        (show Γ(X, V) from i.app V r) • F.presheaf.map f.op s = 0 := by
  classical
  let : CompleteLattice F.Submodule := SheafOfModules.Submodule.instCompleteLattice
  have heq : annihilatorSubsheaf I F i = locallyAnnihilatedSubmodule I F i := by
    change sSup {N : F.Submodule | _} = locallyAnnihilatedSubmodule I F i
    refine le_antisymm (sSup_le fun N hN U t ht V f r ↦ ?_) (le_sSup fun U t ht r ↦ ?_)
    · exact hN V (F.presheaf.map f.op t) (N.toSubmodule.map f.op ht) r
    · simpa using ht U (𝟙 U) r
  rw [heq]
  exact Iff.rfl

end AlgebraicGeometry
