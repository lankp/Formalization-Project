/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/ShortExactTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Short exact sequences and isomorphisms of their second and third terms

## Main results

* `DCAG.ShortComplex.shortExact_of_iso₂₃`: a short exact sequence `0 ⟶ A ⟶ B ⟶ E ⟶ 0` stays short
  exact if `B` and `E` are replaced by isomorphic objects, with maps for which the two squares
  commute.
* `DCAG.ShortComplex.shortExact_transport₂₃`: the same with the composite `A ⟶ B ≅ B'` as the first
  map; the composite of the two new maps is then zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.ShortComplex

/-- Let `0 ⟶ A ⟶ B ⟶ E ⟶ 0` be short exact, let `β : B ≅ B'` and `γ : E ≅ E'` be isomorphisms, and
let `f' : A ⟶ B'` and `g' : B' ⟶ E'` make the two squares commute. Then `0 ⟶ A ⟶ B' ⟶ E' ⟶ 0` is
short exact. -/
theorem shortExact_of_iso₂₃ {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B B' E E' : C} {f : A ⟶ B} {g : B ⟶ E} {h : f ≫ g = 0}
    (hse : (CategoryTheory.ShortComplex.mk f g h).ShortExact)
    (β : B ≅ B') (γ : E ≅ E') {f' : A ⟶ B'} {g' : B' ⟶ E'}
    (hf : f ≫ β.hom = f') (hg : β.hom ≫ g' = g ≫ γ.hom) (h' : f' ≫ g' = 0) :
    (CategoryTheory.ShortComplex.mk f' g' h').ShortExact :=
  CategoryTheory.ShortComplex.shortExact_of_iso
    (S₁ := CategoryTheory.ShortComplex.mk f g h)
    (CategoryTheory.ShortComplex.isoMk (Iso.refl _) β γ
      ((Category.id_comp f').trans hf.symm) hg) hse

/-- Let `0 ⟶ A ⟶ B ⟶ E ⟶ 0` be short exact, let `β : B ≅ B'` and `γ : E ≅ E'` be isomorphisms, and
let `g' : B' ⟶ E'` satisfy `β.hom ≫ g' = g ≫ γ.hom`. Then `0 ⟶ A ⟶ B' ⟶ E' ⟶ 0` is short exact, with
first map `f ≫ β.hom`. -/
theorem shortExact_transport₂₃ {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B B' E E' : C} {f : A ⟶ B} {g : B ⟶ E} {h : f ≫ g = 0}
    (hse : (CategoryTheory.ShortComplex.mk f g h).ShortExact)
    (β : B ≅ B') (γ : E ≅ E') {g' : B' ⟶ E'} (hg : β.hom ≫ g' = g ≫ γ.hom) :
    ∃ h' : (f ≫ β.hom) ≫ g' = 0,
      (CategoryTheory.ShortComplex.mk (f ≫ β.hom) g' h').ShortExact :=
  ⟨by rw [Category.assoc, hg, ← Category.assoc, h, zero_comp],
    shortExact_of_iso₂₃ hse β γ rfl hg _⟩

end DCAG.ShortComplex

end
