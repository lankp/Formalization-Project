/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/GaloisDescentEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.ZariskiEssSurj
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.QuasiCoherent.ZariskiGluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of modules over a scheme without points

## Main results

* `DCAG.Descent.modules_hom_subsingleton_of_isEmpty`: morphisms of sheaves of modules over a scheme
  without points are unique.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry

universe v u

namespace DCAG.Descent

/-! ### Gluing module morphisms along a coproduct presentation -/

/-- Morphisms of sheaves of modules over the empty scheme are unique. -/
theorem modules_hom_subsingleton_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (M N : Z.Modules) :
    Subsingleton (M ⟶ N) := by
  refine ⟨fun φ ψ ↦ Scheme.Modules.hom_ext φ ψ fun U ↦ ?_⟩
  have hU : U = ⊥ := Subsingleton.elim _ _
  subst U
  have hterm := TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf Z.ringCatSheaf).obj N)
  have hzero : (𝟙 (N.presheaf.obj (.op ⊥)) : _ ⟶ _) = 0 := hterm.hom_ext _ _
  have h0 (x : N.presheaf.obj (.op ⊥)) : x = 0 := by
    simpa using congrArg (fun g : N.presheaf.obj (.op ⊥) ⟶ _ => g x) hzero
  have : Subsingleton (N.presheaf.obj (.op ⊥)) := ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  ext x
  exact Subsingleton.elim _ _

end DCAG.Descent

end

end
