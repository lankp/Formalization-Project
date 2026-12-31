/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.CohomologyOfSchemes.Coherence

/-!
# Properties of coherent modules stable under extensions

Let `P` be a property of coherent modules on a scheme which holds for the zero module and, in a
short exact sequence, for the middle term if it holds for the two others.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_iso`: `P` is invariant under isomorphisms of
  coherent modules.

## References

* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

variable {X : Scheme.{u}}

/-- A terminal object of the category of modules on a scheme is a zero object. -/
theorem isZero_terminal : IsZero (⊤_ X.Modules) :=
  (isZero_zero X.Modules).of_iso
    (terminalIsTerminal.uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-- The terminal module is coherent. -/
theorem isCoherent_terminal : (⊤_ X.Modules).IsCoherent :=
  isCoherent_of_isZero isZero_terminal

variable (P : X.Modules → Prop)

/-- Let `P` be a property of coherent modules which holds for the zero module and is stable under
extensions.  Then `P` holds for a coherent module isomorphic to one for which it holds. -/
theorem property_of_iso (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    {F G : X.Modules} (e : F ≅ G) (hF : F.IsCoherent) (hPF : P F) : P G :=
  have := hF
  hext (ShortComplex.mk e.hom (0 : G ⟶ ⊤_ X.Modules) (by simp))
    (ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance)
      inferInstance (isZero_terminal.epi _))
    hF (isCoherent_of_iso e.symm) isCoherent_terminal hPF hzero

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
