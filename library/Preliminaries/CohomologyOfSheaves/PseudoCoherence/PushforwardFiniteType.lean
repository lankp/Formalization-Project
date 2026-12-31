/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardReflect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward

/-!
# Modules of finite type and pushforward along a closed embedding

Let `i : Z ⟶ X` be a morphism of ringed spaces whose underlying map is a closed embedding. A module
on `Z` is of finite type if its pushforward is. If `Ri_*E` is `m`-pseudo-coherent and `E` has no
cohomology in degrees above `p ≥ m`, then the cohomology of `E` in degree `p` is of finite type.

## Main results

* `AlgebraicGeometry.RingedSpace.isFiniteType_of_isFiniteType_pushforward`.
* `AlgebraicGeometry.RingedSpace.isFiniteType_homology_of_isPseudoCoherentFrom_derivedPushforward`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction

universe d u

namespace AlgebraicGeometry.RingedSpace

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base)

include hi

/-- If the pushforward of a module on `Z` is a quotient of `O_X^{⊕ n}`, then the module is a
quotient of `O_Z^{⊕ n}`. -/
private theorem exists_epi_finiteFree_of_epi_pushforward {G : OXMod.{u, u} Z} {n : ℕ}
    (q : finiteFree X n ⟶ (pushforwardOXMod i).obj G) (hq : Epi q) :
    ∃ q' : finiteFree Z n ⟶ G, Epi q' := by
  let F : OXMod.{u, u} X ⥤ OXMod.{u, u} Z := modulePullback i
  let e : F.obj (finiteFree X n) ≅ finiteFree Z n := modulePullbackFiniteFreeIso i n
  let adj : F ⊣ pushforwardOXMod i := modulePullbackPushforwardAdjunction i
  let l := (adj.homEquiv (finiteFree X n) G).symm q
  have hl : adj.unit.app (finiteFree X n) ≫ (pushforwardOXMod i).map l = q :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have : Epi l := epi_of_epi_map_pushforwardOXMod i hi l (epi_of_epi_fac hl)
  exact ⟨e.inv ≫ l, epi_comp _ _⟩

/-- A module on `Z` whose pushforward is of finite type is of finite type. -/
theorem isFiniteType_of_isFiniteType_pushforward (F : OXMod.{u, u} Z)
    (h : SheafOfModules.IsFiniteType (R := structureSheafOfRings X) ((pushforwardOXMod i).obj F)) :
    SheafOfModules.IsFiniteType (R := structureSheafOfRings Z) F := by
  refine isFiniteType_of_exists_local_epi F fun z ↦ ?_
  obtain ⟨U, hzU, n, q, hq⟩ := exists_epi_finiteFree_of_isFiniteType
    ((pushforwardOXMod i).obj F) h (i.hom.base z)
  obtain ⟨q', hq'⟩ := exists_epi_finiteFree_of_epi_pushforward (restrictHom i U)
    (isClosedEmbedding_restrictHom i U hi) (q ≫ ((restrictPushforwardIso i U).app F).hom)
    (epi_comp _ _)
  exact ⟨(Opens.map i.hom.base).obj U, hzU, _,
    (isDirectSummandOfFiniteFree_iff_retract _).mpr ⟨n, ⟨Retract.refl _⟩⟩, q', hq'⟩

/-- Let `p ≥ m`. If `Ri_*E` is `m`-pseudo-coherent and `E` has no cohomology in degrees above `p`,
then the cohomology of `E` in degree `p` is of finite type. -/
theorem isFiniteType_homology_of_isPseudoCoherentFrom_derivedPushforward
    [HasDerivedCategory.{d} (OXMod.{u, u} Z)] [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} Z)) (m p : ℤ) (hmp : m ≤ p)
    (h : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m)
    (hvanish : ∀ j : ℤ, p < j →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E)) :
    SheafOfModules.IsFiniteType (R := structureSheafOfRings Z)
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) p).obj E) :=
  isFiniteType_of_isFiniteType_pushforward i hi _ (SheafOfModules.IsFiniteType.of_iso
    (R := structureSheafOfRings X)
    (isFiniteType_homology_of_isPseudoCoherentFrom _ p (h.mono hmp)
      fun j hj ↦ (isZero_homology_derivedPushforward_iff i hi E j).mpr (hvanish j hj))
    (homologyDerivedPushforwardOXModIso i hi E p))

end AlgebraicGeometry.RingedSpace

end
