/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/InverseImageLocalUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.Tags.StacksAttribute
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The unit of an inverse image of a sheaf of rings
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.LocalRingedness

universe t w v u w' v' u'

-- Mathlib's instance deriving `HasBinaryProduct (G.obj X) (G.obj Y)` from a preserved
-- product sends the search for `ringSheaf R ⨯ ringSheaf R` into `Sheaf J RingCat`, where it
-- times out.
attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{w'})

/-- The unit of the inverse image of `R` is that of `R`. -/
lemma ringOneObj_pullback (X : Cᵒᵖ) :
    Sheaf.ringOneObj (pullbackRingSheaf J Φ R) (Sheaf.sectionsFunctor J X) =
      Sheaf.ringOneObj R (Φ ⋙ Sheaf.sectionsFunctor J X) :=
  Sheaf.sectionsFunctor_map_ringOneHom (pullbackRingSheaf J Φ R) X default

end Pullback

end DCAG.Sheaves.LocalRingedness
