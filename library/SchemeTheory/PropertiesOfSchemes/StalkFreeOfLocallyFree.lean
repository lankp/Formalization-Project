/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFreeBridge/StalkFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: a part of the file; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Stalks of locally free sheaves

The stalk of a locally free sheaf of modules on a scheme is free over the local ring.
-/
@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.StalkFreeBridge

variable {X : Scheme.{u}}

/-- At a point of a member of locally free local generators data, the stalk is a free module over
the local ring. -/
theorem free_stalk_of_isLocallyFreeData (M : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [q.IsLocallyFreeData] (i : q.I)
    {x : X} (hx : x ∈ q.X i) :
    Module.Free (ToType (X.presheaf.stalk x)) (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
  (nonempty_stalkBasis_of_isLocallyFreeData M q i hx).elim Module.Free.of_basis

/-- **The stalk of a locally free sheaf of modules on a scheme is free** over the local ring at
that point, with no finiteness hypothesis anywhere. In the numbering of Stacks Tag 05P2 this is
the stalkwise half of the implication (3) ⟹ (2); it is the statement whose absence
`library/SchemeTheory/PropertiesOfSchemes/FiniteLocallyFree.lean` records as the obstruction to the
remaining implications of that tag. -/
theorem free_stalk_of_isLocallyFree (M : X.Modules)
    [hM : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) M] (x : X) :
    Module.Free (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) := by
  obtain ⟨q, hq⟩ := hM.exists_isLocallyFreeData
  have := hq
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  exact free_stalk_of_isLocallyFreeData M q i hi

end DCAG.StalkFreeBridge

end
