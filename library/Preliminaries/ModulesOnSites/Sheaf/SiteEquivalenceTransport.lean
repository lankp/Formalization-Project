/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteEquivalenceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Sheaves of modules on equivalent sites

## Main definitions

* `DCAG.SheafOfModules.reindexEquivalence`: an equivalence of sites induces an equivalence of the
  categories of sheaves of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

universe w m u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- The sheaf of rings transported along an equivalence of sites `e : C' ≌ C`, that is, the
direct image of the sheaf of rings `R` under `e.functor`. -/
abbrev reindexRing (J' : GrothendieckTopology C') (e : C' ≌ C)
    [e.functor.IsContinuous J' J] (R : Sheaf J RingCat.{w}) : Sheaf J' RingCat.{w} :=
  (e.functor.sheafPushforwardContinuous RingCat.{w} J' J).obj R

variable (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})

/-- The structure map of the inverse of an equivalence of ringed sites: the counit of `e`
identifies `R` with the direct image under `e.inverse` of the transported sheaf of rings. -/
def reindexBackSharp : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J J').obj
    (reindexRing J' e R) :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op e.counit) R.obj)

/-- Transporting along an equivalence of sites is an equivalence of the categories of sheaves of
modules. -/
noncomputable def reindexEquivalence :
    SheafOfModules.{m} R ≌ SheafOfModules.{m} (reindexRing J' e R) :=
  SheafOfModules.pushforwardPushforwardEquivalence (J := J') (K := J)
    e (𝟙 (reindexRing J' e R)) (reindexBackSharp e R) (by rfl) (by
      ext A : 2
      change 𝟙 _ ≫ R.obj.map _ ≫ R.obj.map _ = 𝟙 _
      rw [Category.id_comp, ← R.obj.map_comp, ← R.obj.map_id]
      congr 1
      simp [← op_comp])

end DCAG.SheafOfModules

end
