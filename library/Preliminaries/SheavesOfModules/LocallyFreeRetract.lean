/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/LocallyFreeRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
import Preliminaries.Tags.StacksAttribute

/-!
# A direct summand of a finite locally free sheaf of modules is finite locally free

Let `(X, 𝒪_X)` be a ringed space whose stalks `𝒪_{X,x}` are local rings, and let `H` be a
finite locally free sheaf of `𝒪_X`-modules. A direct summand `F` of `H` — a categorical
`CategoryTheory.Retract` of `H` in the category of sheaves of modules — is again finite locally
free.

The argument is the one of the source, in three steps. First, `F` is of finite presentation: a
retract of a free sheaf of modules on a finite index set is the cokernel of the idempotent
complementary to the retraction, which presents it by finitely many generators and finitely many
relations; applying this on the members of a local free presentation of `H` turns a retract of
`H` into a sheaf with finite quasi-coherent presentation data. Second, at every point the stalk
`F_x` is a free module of finite rank: it is a retract of `H_x`, which is finite free because
`H` is trivialised near `x`, so `F_x` is finite and flat, and a finite flat module over a local
ring is free. Third, [Stacks, Tag 0B8J] upgrades each of those free stalks to a free restriction
of `F` on an open neighbourhood, and those neighbourhoods cover `X`.

## Implementation notes

`CategoryTheory.Category (SheafOfModules R)` cannot be synthesised at the concrete site
`Opens X`: the hom-universe of `SheafOfModules.instCategory` is a `max`, and the unification
`max ?a ?b ≟ u` fails. The instance is therefore installed as a `local instance` with its levels
written out, which is what lets the ordinary `≫`/`𝟙`/projection notation be used below. Nothing
escapes the file, and at this site there is no competing route to the instance.

The stalk of a sheaf of modules over `𝒪_X` carries two actions of scalars that are not the same
term: one over the `RingCat`-valued stalk of `LocallyFreeRank.toRingSheaf X O`, which is what
[Stacks, Tag 0B8J] is stated over, and one over the `CommRingCat`-valued stalk of `O`, which is
what `LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp` and the local-ring hypothesis are
stated over. `SemilinearStalk.commStalkRingEquiv` identifies the two rings and
`commStalkRingEquiv_smul_eq'` below says the actions correspond, so the freeness obtained over the
second is transported to the first by `linearEquivFinsuppOfRingEquiv`.

`commStalkRingEquiv_smul_eq'` is `SemilinearStalk.comm_smul_eq` for a *sheaf* of commutative
rings, reproved rather than derived. The reproof is no longer forced — the remark it used to
carry, that `comm_smul_eq` was monomorphic at `TopCat.{0}`, is out of date now that
`Topology/Sheaves/Functors/Module/SemilinearStalk.lean` declares `universe u` — so this
declaration is a candidate for collapsing onto `SemilinearStalk.comm_smul_eq O.obj`. What was
recorded against doing so is a heartbeat finding rather than a universe one: pulling the
further instances of `AlgebraicGeometry/Divisors/AssociatedPoints/` into scope made
`isFiniteLocallyFree_of_retract` die with a `whnf` heartbeat timeout, with no other change to
the file.

The rank theory of [Stacks, Tag 01C9] is not needed, although the source's argument goes through
it. What the stalk computation requires of a trivialisation of `H` near `x` is only that its
index set be finite, and taking the trivialisation that the finite locally free data of `H`
itself provides on a cover member containing `x` makes that immediate: the index set is then
`(q.generators j).I`, finite by `q.IsFiniteType`. So no well-definedness of the rank, and hence
no nontriviality hypothesis on the stalks, enters.

## References

* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SheafOfModules

/-! ### Transporting a finsupp presentation along a ring equivalence of the scalars -/

/-- The `CommRingCat`-valued and `RingCat`-valued stalk actions on the stalk of a presheaf of
modules agree through `SemilinearStalk.commStalkRingEquiv`. This is
`SemilinearStalk.comm_smul_eq` for a sheaf of commutative rings, reproved; see the
implementation notes. -/
theorem commStalkRingEquiv_smul_eq' {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    (M : PresheafOfModules.{u} (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (s : TopCat.Presheaf.stalk (C := RingCat.{u})
      (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :
    SemilinearStalk.commStalkRingEquiv O.obj x s • m = s • m := by
  obtain ⟨U₁, hU₁, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq
    (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) s
  obtain ⟨U₂, hU₂, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have hmem : x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  set rr : ToType (O.obj.obj (op (U₁ ⊓ U₂))) :=
    (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map (homOfLE inf_le_left).op r₀ with hrr
  set mm : ToType (M.presheaf.obj (op (U₁ ⊓ U₂))) :=
    M.presheaf.map (homOfLE inf_le_right).op m₀ with hmm
  have hr' : TopCat.Presheaf.germ (C := RingCat.{u})
      (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) (U₁ ⊓ U₂) x hmem rr = s := by
    simpa only [hrr, TopCat.Presheaf.germ_res_apply] using hr
  have hm' : TopCat.Presheaf.germ M.presheaf (U₁ ⊓ U₂) x hmem mm = m := by
    simpa only [hmm, TopCat.Presheaf.germ_res_apply] using hm
  rw [← hr', ← hm', SemilinearStalk.commStalkRingEquiv_germ]
  exact (PresheafOfModules.germ_smul M x (U₁ ⊓ U₂) hmem rr mm).symm.trans
    (PresheafOfModules.germ_ringCat_smul M x (U₁ ⊓ U₂) hmem rr mm)

/-! ### Finite presentation of a retract -/

section Space

variable {X : TopCat.{u}}

/-- `CategoryTheory.Category (SheafOfModules R)` at the concrete site `Opens X`. Instance
search cannot produce it there, because the hom-universe of `SheafOfModules.instCategory` is a
`max` and `max ?a ?b ≟ u` does not unify; writing the levels out fixes it. -/
local instance categorySheafOfModules (R : TopCat.Sheaf RingCat.{u} X) :
    Category.{u} (_root_.SheafOfModules.{u} R) :=
  _root_.SheafOfModules.instCategory.{u, u, u, u}

end Space

/-! ### Tag 0BCI -/

section Main

variable {X : TopCat.{u}} {O : TopCat.Sheaf CommRingCat.{u} X}

/-- The category structure on sheaves of modules over the ring sheaf underlying `O`. -/
local instance categorySheafOfModulesToRingSheaf :
    Category.{u} (_root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)) :=
  _root_.SheafOfModules.instCategory.{u, u, u, u}

end Main

end AlgebraicGeometry.SheafOfModules

end
