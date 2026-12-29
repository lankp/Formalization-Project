/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdealPowerDegreeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdealPowerSubmoduleArtinRees
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

/-!
# The ideal-power filtration of a complex in one degree

Fix a complex `𝓕^•` of modules on a scheme `X`, a quasi-coherent sheaf of ideals `𝓘` and a degree
`p`, and work inside the single module `L = 𝓕^p`. The cycles `Z = ker(d^p)` and the boundaries
`B = im(d^{p-1})` are submodules of `L`, as are the ideal-power multiple `P n = 𝓘^n L`, the image
`C n = d^{p-1}(𝓘^n 𝓕^{p-1})` and the ideal-power multiple `G m = 𝓘^m Z` of the cycles. These are
the subobjects out of which the homology of `𝓕^•` and of `𝓘^n 𝓕^•` in degree `p` are cut, and this
file establishes the containments between them, together with the two forms of Artin-Rees that the
comparison of those homologies needs:

`Z ⊓ P n ≤ G (n - c)` and `B ⊓ P n ≤ C (n - c)`,

for one constant `c`, which is the sheaf-theoretic replacement for the two applications of
Artin-Rees in the algebraic statement.

## References

* [Stacks Project, Tag 0G4R](https://stacks.math.columbia.edu/tag/0G4R)
* [Stacks Project, Tag 0G3K](https://stacks.math.columbia.edu/tag/0G3K)
* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

attribute [local instance] AlgebraicGeometry.sectionsModuleΓSheaf

/-! ### Generic complements on sections -/

/-- The sectionwise kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
lemma isQuasicoherent_kernelSubmodule {M N : X.Modules} (g : M ⟶ N) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) :
    ((DCAG.Algebraization.kernelSubmodule g).toSheafOfModules : X.Modules).IsQuasicoherent :=
  have := hM
  have := hN
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (DCAG.Algebraization.kernelSubmoduleIso g).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel g)

end DCAG.Duality

end
