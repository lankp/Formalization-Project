/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Ext.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic

@[expose] public section

/-!
# Ext out of a pseudo-coherent complex

Let `R` be a ring and let `K` be an object of the derived category `D(R)`. Two consequences of
pseudo-coherence of `K` are recorded here, and the first of them is shown to characterise it.

First, `Ext` out of `K` commutes with filtered colimits in the second variable, in the range
controlled by the pseudo-coherence bound: if `K` is `m`-pseudo-coherent and `M : ι ⥤ ModuleCat R`
is a filtered diagram of modules, then the canonical map
`colim Extⁿ(K, Mᵢ) → Extⁿ(K, colim Mᵢ)` is an isomorphism for `n < -m` and is injective for
`n = -m`. Here `Extⁿ(K, N)` is realised as the abelian group `Hom_{D(R)}(K, N[0]⟦n⟧)`, so being
an isomorphism (resp. a monomorphism) of `AddCommGrpCat` says exactly that the canonical map is
bijective (resp. injective).

Conversely, if `K` is cohomologically bounded above, this colimit property characterises
`m`-pseudo-coherence: if for every filtered diagram of modules the comparison map is bijective
for `n < -m` and injective for `n = -m`, then `K` is `m`-pseudo-coherent. Being bounded above is
expressed as the existence of an integer `b` with `K` at most `b` for the canonical t-structure.

Second, the cohomology of a pseudo-coherent complex is detected by maps to finitely presented
modules: for every `i` there is a finitely presented `R`-module `M` and a morphism
`K ⟶ M[-i]` in `D(R)` whose effect on degree-`i` cohomology is injective. The object `M[-i]` is
realised as the single complex with `M` placed in degree `i`, and the canonical identification of
its degree-`i` cohomology with `M` is folded into the asserted monomorphism.

## Main definitions

No new definitions are introduced.

## References

* [Stacks Project, Tag 0G8W](https://stacks.math.columbia.edu/tag/0G8W)
* [Stacks Project, Tag 0G8X](https://stacks.math.columbia.edu/tag/0G8X)
* [Stacks Project, Tag 0G8Y](https://stacks.math.columbia.edu/tag/0G8Y)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization Opposite

-- We use the standard construction of the derived category of an abelian category, which
-- supplies the triangulated structure and the cohomology functors `Hⁱ`.
attribute [local instance] HasDerivedCategory.standard

open DCAG.HomologyColimit

namespace DCAG.PseudoCoherence

universe u v

section FilteredColimits

/-- An approximation that is an isomorphism above `m` and surjective at `m`
has a cone with homology below `m`. -/
lemma cone_isLE_of_homology_iso_and_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (T : Pretriangulated.Triangle (DerivedCategory C))
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₁))
    (hepi : Epi ((DerivedCategory.homologyFunctor C m).map T.mor₁)) :
    T.obj₃.IsLE (m - 1) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hmi : m ≤ i := by omega
  have hiEpi : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₁) := by
    rcases eq_or_lt_of_le hmi with rfl | hlt
    · exact hepi
    · let : IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₁) := hiso i hlt
      infer_instance
  have hiMono : Mono ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) := by
    let : IsIso ((DerivedCategory.homologyFunctor C (i + 1)).map T.mor₁) :=
      hiso (i + 1) (by omega)
    infer_instance
  have hf : (DerivedCategory.homologyFunctor C i).map T.mor₂ = 0 :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mp hiEpi
  have hg : DerivedCategory.HomologySequence.δ T i (i + 1) = 0 :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1)).mp
      hiMono
  exact (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1)).isZero_X₂ hf hg

end FilteredColimits

end DCAG.PseudoCoherence

end
