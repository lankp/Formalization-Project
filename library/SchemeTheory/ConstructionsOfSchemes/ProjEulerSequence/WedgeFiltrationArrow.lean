/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/WedgeFiltrationArrow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.ProjEulerSequence.KoszulContraction
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.WedgeFiltrationGlobal

/-!
# The Koszul contraction of the exterior-power filtration of the Euler sequence

Let `R` be a commutative ring, grade `R[T₀, …, Tₙ]` by total degree and write `X = ℙⁿ_R`,
`E = 𝒪_X(-1)^{⊕ (n+1)}` and `Ω = Ω_{X/R}`. The Euler sequence

`0 ⟶ Ω ⟶ E --g--> 𝒪_X ⟶ 0`

exhibits `Ω` as a subsheaf of `E` with invertible quotient, and
`SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.WedgeFiltration` proves that the induced
two-step filtration

`0 ⟶ ⋀^{p+1} Ω ⟶ ⋀^{p+1} E ⟶ ⋀^p Ω ⟶ 0`

of each exterior power is short exact *at every stalk*, where it splits, while recording that no
global third arrow was available: the value of a morphism `⋀^{p+1} E ⟶ ⋀^p Ω` on a wedge of
local sections needs a splitting of the Euler sequence, which exists only locally.

**This file supplies the global morphism that replaces it, and computes its stalks.** The
morphism available globally is the *Koszul contraction* against `g`,

`ι_g : ⋀^{p+1} E ⟶ ⋀^p E`,

of `Preliminaries.SheavesOfModules.ProjEulerSequence.KoszulContraction`, whose value on a wedge is
the alternating sum `∑ k, (-1)ᵏ g(sₖ) · (s₀ ∧ ⋯ ∧ ŝₖ ∧ ⋯ ∧ s_{p+1})` — a formula needing no
splitting. Its stalk is computed here, in two stages.

First, for an arbitrary sheaf of modules `M` on a topological space with a morphism
`φ : M ⟶ 𝒪` into the unit sheaf of modules, the stalk of `SheafOfModules.exteriorContraction` is
the module-level contraction `exteriorPower.contraction` against the functional on the stalk whose
value on a germ is the germ of the value of `φ`, under the comparison isomorphism
`(⋀ᵐ M)ₓ ≅ ⋀ᵐ(Mₓ)` of Stacks Tag 01CH. This is the identity the implementation notes of
`KoszulContraction` left open, and it is proved where the comparison is pinned down: on germs of
wedges of local sections, where both sides are the same alternating sum of germs.

Second, for the Euler sequence, the splitting `E_x ≅ Ω_x × 𝒪_x` of the stalk turns that
module-level contraction into something visibly in the image of `⋀^p` of the first arrow:
contraction against the projection to `𝒪_x` kills the first summand of
`⋀^{p+1}(Ω_x × 𝒪_x) ≅ ⋀^{p+1}(Ω_x) × ⋀^p(Ω_x)` and recovers the second, so the value of the
contraction at `x` is the image, under `⋀^p` of the first arrow, of the stalkwise projection
`eulerWedgeStalkProj` of the filtration. That is the stalkwise factorization which a global
factorization of `ι_g` through the monomorphism `⋀^p Ω ⟶ ⋀^p E` is read off.

## Main results

* `exteriorPower.map_comp_contraction`: **contraction is natural in the module**,
  `⋀ᵖg ∘ ι_{ξ∘g} = ι_ξ ∘ ⋀^{p+1}g`.
* `SheafOfModules.exteriorPowerStalkEquiv_stalkMapL_exteriorContraction`: **the stalk of the
  Koszul contraction on the exterior powers of a sheaf of modules is the module-level Koszul
  contraction of the stalk.** Its germ-level form is
  `SheafOfModules.exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_germ_ιMulti`.
* `SheafOfModules.exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti`: the comparison isomorphism of
  Tag 01CH on the germ of a wedge of local sections, written with the comparison morphism of Tag
  01CG rather than with the ordered product in the graded algebra.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv_germ`: the identification of the
  stalk of the unit sheaf of modules with the stalk of the sheaf of rings carries a germ to the
  germ of the same section.

## Implementation notes

**Why the scalars are moved one map at a time.** The germ-level identity is checked on the germ of
a wedge of local sections, where the contraction is an alternating sum with coefficients in the
ring of sections `𝒪(U)`. Three maps carry that sum into the stalk — the comparison morphism of
Tag 01CG, which is `𝒪(U)`-linear; the germ map, which is semilinear along `𝒪(U) → 𝒪ₓ`; and the
comparison isomorphism of Tag 01CH, which is `𝒪ₓ`-linear — so no single `map_sum` applies to the
composite. `SheafOfModules.germ_smul_sum_extPowCmp` moves the coefficients out one map at a time,
using `PresheafOfModules.germₛₗ` for the middle step, where `map_smulₛₗ` is available.

**This is the route the implementation notes of `KoszulContraction` prescribe, and the reason is
unchanged.** The natural proof — base change along the germ maps, `extPowStalkL_germ`, followed by
`Koszul.mapₛₗ_contraction` — compares the `CommRingCat` and `RingCat` spellings of the ring of
sections inside a single `ExteriorAlgebra`, which unfolds the Clifford quotient and does not
elaborate. Everything below instead stays at one spelling: the sectionwise formula
`SheafOfModules.extPowCmp_app_exteriorContraction_ιMulti` and
`DCAG.RegularSequence.koszulD_ιMulti` are both at the `RingCat` spelling, the passage to the
stalk is the germ map, and `exteriorPower.contraction_eq_koszulD` bridges the two module-level
spellings of the contraction at the end.

**`rw` is unusable on the module-level steps as well, for a different reason.** Rewriting with
`exteriorPower.map_comp` inside a goal about exterior powers of a stalk exhausts the heartbeat
budget while the unifier matches `⋀ᵖg ∘ₗ ⋀ᵖf`, in a declaration where only one ring is in play;
this is unification, not a spelling mismatch, and the cure is to apply `exteriorPower.map_comp` to
its arguments and use `DFunLike.congr_fun`. `contraction_eulerStalkDual` is written that way,
and it had to be split off from `eulerWedgeStalkEquivSelf_stalkMapL_eulerWedgeContraction`, which
exceeds the budget as a single declaration; `eulerWedgeStalkProj_eq`, which is `rfl`, is split
off for the same reason.

**A declaration binder may not reuse the name of a section variable**, so the degree and the point
are binders of each declaration below rather than section variables, in the order `(p, x)` that
`WedgeFiltration` uses.

**The germ formula for the stalk of the unit sheaf of modules is imported, not reproved.** It is
`LocallyFreeRank.unitStalkLEquiv_germ`, the germ formula of `LocallyFreeRank.unitStalkLEquiv`,
stated next to it; it is what turns the stalk of the Euler surjection into a functional with a
germ formula.

**No `@[stacks]` attribute.** Tag 062K is the definition of the Koszul complex, whose derivation
`KoszulContraction` already constructs, and Tag 01CH is the comparison isomorphism, already
carried elsewhere; the stalk of the contraction is a compatibility between the two and not an
assertion of either, so choosing a covering set is a judgement for the integrator.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry

universe u

/-! ### Contraction and functoriality of exterior powers of modules -/

namespace exteriorPower

section Naturality

variable {S : Type u} [CommRing S] {M N : Type u} [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]

/-- **Contraction is natural in the module.** For `g : M ⟶ N` and a functional `ξ` on `N`,
pushing forward along `g` after contracting against `ξ ∘ g` is contracting against `ξ` after
pushing forward: both send a wedge `m₀ ∧ ⋯ ∧ mₚ` to
`∑ i, (-1)ⁱ ξ(g mᵢ) · (g m₀ ∧ ⋯ ∧ ĝ mᵢ ∧ ⋯ ∧ g mₚ)`. -/
theorem map_comp_contraction (ξ : N →ₗ[S] S) (g : M →ₗ[S] N) (m : ℕ) :
    map m g ∘ₗ contraction (ξ ∘ₗ g) m = contraction ξ m ∘ₗ map (m + 1) g := by
  refine linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply, Function.comp_apply, map_apply_ιMulti,
    contraction_ιMulti, map_sum, map_zsmul, LinearMap.map_smul_of_tower, LinearMap.comp_apply]
  rfl

end Naturality

end exteriorPower

/-! ### The stalk of the Koszul contraction on exterior powers of a sheaf of modules -/

namespace SheafOfModules

section ContractionStalk

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (A : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
  (gen : M ⟶ A.piece 1) (hA : GradedAlgebra.IsExteriorAlgebra A gen)

/-- **The comparison isomorphism of Tag 01CH on the germ of a wedge of local sections**, written
with the comparison morphism of Tag 01CG rather than with the ordered product in `A`. This is
`SheafOfModules.exteriorPowerStalkEquiv_germ_homogeneousProd` read through
`DCAG.GradedAlgebra.extCmpSections_ιMulti`. -/
theorem exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti (m : ℕ) (x : ↥X) (U : Opens ↥X)
    (hx : x ∈ U) (s : Fin m → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
          ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
              gen hA.1 m).app (op U)
            (exteriorPower.ιMulti
              ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m s))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) m
        fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i) := by
  refine Eq.trans (congrArg (fun z => exteriorPowerStalkEquiv A gen hA m x
      (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx z))
    (DCAG.GradedAlgebra.extCmpSections_ιMulti A.toPresheafGradedAlgebra gen.val
      (fun Y y => hA.1 Y y) m (op U) s)) ?_
  exact exteriorPowerStalkEquiv_germ_homogeneousProd A gen hA m x U hx s

variable (φ : M ⟶ SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))

/-- A germ of a finite `O(U)`-linear combination of local sections of `⋀ᵐ M`, read through the
comparison of Tag 01CH, is the combination of the germs with the germs of the coefficients. The
three maps involved are linear, semilinear and linear over three different rings, so the
coefficients are moved out one map at a time. -/
theorem germ_smul_sum_extPowCmp (m : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (a : Fin (m + 1) → ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)))
    (w : Fin (m + 1) → (PresheafOfModules.extPow m M.val).obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
          ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
              gen hA.1 m).app (op U) (∑ k, a k • w k))) =
      ∑ k, TopCat.Presheaf.germ Osharp.obj U x hx (a k) •
        exteriorPowerStalkEquiv A gen hA m x
          (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
            ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
                gen hA.1 m).app (op U) (w k))) := by
  change exteriorPowerStalkEquiv A gen hA m x
    (PresheafOfModules.germₛₗ (A.piece (m : ℤ)).val x U hx _) = _
  simp only [map_sum, map_smul, map_smulₛₗ]
  rfl

/-- The germ of a signed value of the sectionwise functional of `φ` is the signed value of a
functional on the stalk whose values on germs are the germs of the values. -/
theorem germ_sign_mul_unitDualApp (x : ↥X) (U : Opens ↥X) (hx : x ∈ U) (k : ℕ)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (t : M.val.obj (op U)) :
    TopCat.Presheaf.germ Osharp.obj U x hx
        ((-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) ^ k *
          unitDualApp φ (op U) t) =
      (-1 : ↑(TopCat.Presheaf.stalk Osharp.obj x)) ^ k *
        ψ (TopCat.Presheaf.germ M.val.presheaf U x hx t) := by
  simp only [map_mul, map_pow, map_neg, map_one, hψ U hx t]

/-- **The stalk of the Koszul contraction on the germ of a wedge of local sections** is the
module-level contraction of the wedge of the germs. Both sides are the alternating sum
`∑ k, (-1)ᵏ ψ(sₖ) · (s₀ ∧ ⋯ ∧ ŝₖ ∧ ⋯ ∧ sₘ)` of germs. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_germ_ιMulti (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (U : Opens ↥X) (hx : x ∈ U) (s : Fin (m + 1) → M.val.obj (op U)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
          (TopCat.Presheaf.germ (A.piece ((m + 1 : ℕ) : ℤ)).val.presheaf U x hx
            ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
                gen hA.1 (m + 1)).app (op U)
              (exteriorPower.ιMulti
                ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (m + 1) s)))) =
      exteriorPower.contraction ψ m
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1)
          fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i)) := by
  have hterm : ∀ k : Fin (m + 1),
      TopCat.Presheaf.germ Osharp.obj U x hx
          ((-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) ^ (k : ℕ) *
            unitDualApp φ (op U) (s k)) •
          exteriorPowerStalkEquiv A gen hA m x
            (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx
              ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
                  gen hA.1 m).app (op U)
                (exteriorPower.ιMulti
                  ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m
                  fun j => s (k.succAbove j)))) =
        ((-1 : ↑(TopCat.Presheaf.stalk Osharp.obj x)) ^ (k : ℕ) *
            ψ (TopCat.Presheaf.germ M.val.presheaf U x hx (s k))) •
          exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) m
            fun j => TopCat.Presheaf.germ M.val.presheaf U x hx (s (k.succAbove j)) := fun k =>
    congrArg₂ (· • ·) (germ_sign_mul_unitDualApp φ x U hx (k : ℕ) ψ hψ (s k))
      (exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti A gen hA m x U hx fun j => s (k.succAbove j))
  refine Eq.trans (congrArg (exteriorPowerStalkEquiv A gen hA m x)
    (PresheafOfModules.stalkMapL_germ x (exteriorContraction M A gen hA φ m).val U hx _)) ?_
  refine Eq.trans (congrArg (fun z => exteriorPowerStalkEquiv A gen hA m x
      (TopCat.Presheaf.germ (A.piece (m : ℤ)).val.presheaf U x hx z))
    (extPowCmp_app_exteriorContraction_ιMulti M A gen hA φ m (op U) s)) ?_
  refine Eq.trans (germ_smul_sum_extPowCmp A gen hA m x U hx
    (fun k => (-1 : (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) ^ (k : ℕ) *
      unitDualApp φ (op U) (s k))
    (fun k => exteriorPower.ιMulti
      ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m
      fun j => s (k.succAbove j))) ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ => hterm k) ?_
  exact Eq.trans
    (DCAG.RegularSequence.koszulD_ιMulti ψ m
      (fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i))).symm
    (DFunLike.congr_fun (exteriorPower.contraction_eq_koszulD ψ m) _).symm

/-- `SheafOfModules.exteriorPowerStalkEquiv_stalkMapL_exteriorContraction` read on the inverse of
the comparison of Tag 01CH on the source. Both sides are linear and wedges of vectors span an
exterior power, so it suffices to check this on a wedge of germs; a finite family of germs is a
family of germs of sections over one neighbourhood. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_symm (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (w : ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^(m + 1)
      ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
          ((exteriorPowerStalkEquiv A gen hA (m + 1) x).symm w)) =
      exteriorPower.contraction ψ m w := by
  have hgen : ∀ v : Fin (m + 1) → ↑(TopCat.Presheaf.stalk M.val.presheaf x),
      exteriorPowerStalkEquiv A gen hA m x
          (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val
            ((exteriorPowerStalkEquiv A gen hA (m + 1) x).symm
              (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1) v))) =
        exteriorPower.contraction ψ m
          (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1) v) := by
    intro v
    refine (exists_germ_eq_family M x (m + 1) v).elim fun U h1 => h1.elim fun hx h2 =>
      h2.elim fun s hs => ?_
    have hv : v = fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i) :=
      funext fun i => (hs i).symm
    subst hv
    have hsymm : (exteriorPowerStalkEquiv A gen hA (m + 1) x).symm
          (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) (m + 1)
            fun i => TopCat.Presheaf.germ M.val.presheaf U x hx (s i)) =
        TopCat.Presheaf.germ (A.piece ((m + 1 : ℕ) : ℤ)).val.presheaf U x hx
          ((A.extPowCmp (hO := (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property)
              gen hA.1 (m + 1)).app (op U)
            (exteriorPower.ιMulti
              ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (m + 1) s)) :=
      (LinearEquiv.symm_apply_eq _).2
        (exteriorPowerStalkEquiv_germ_extPowCmp_ιMulti A gen hA (m + 1) x U hx s).symm
    refine Eq.trans (congrArg (fun y => exteriorPowerStalkEquiv A gen hA m x
      (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val y)) hsymm) ?_
    exact exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_germ_ιMulti A gen hA φ m x ψ hψ
      U hx s
  have hL : (exteriorPowerStalkEquiv A gen hA m x).toLinearMap ∘ₗ
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val ∘ₗ
          (exteriorPowerStalkEquiv A gen hA (m + 1) x).symm.toLinearMap) =
      exteriorPower.contraction ψ m :=
    LinearMap.ext_on_range (exteriorPower.ιMulti_span _ (m + 1) _) hgen
  exact DFunLike.congr_fun hL w

/-- **The stalk of the Koszul contraction is the Koszul contraction of the stalk.** For a
morphism `φ : M ⟶ 𝒪` into the unit sheaf of modules and a functional `ψ` on the stalk whose
value on a germ is the germ of the value of `φ`, the stalk at `x` of
`SheafOfModules.exteriorContraction` is `exteriorPower.contraction ψ`, under the comparison
isomorphism `(⋀ᵐ M)ₓ ≅ ⋀ᵐ(Mₓ)` of Tag 01CH. -/
theorem exteriorPowerStalkEquiv_stalkMapL_exteriorContraction (m : ℕ) (x : ↥X)
    (ψ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk Osharp.obj x))
    (hψ : ∀ (V : Opens ↥X) (hv : x ∈ V) (t : M.val.obj (op V)),
      ψ (TopCat.Presheaf.germ M.val.presheaf V x hv t) =
        TopCat.Presheaf.germ Osharp.obj V x hv (unitDualApp φ (op V) t))
    (t : ↑(TopCat.Presheaf.stalk (A.piece ((m + 1 : ℕ) : ℤ)).val.presheaf x)) :
    exteriorPowerStalkEquiv A gen hA m x
        (PresheafOfModules.stalkMapL x (exteriorContraction M A gen hA φ m).val t) =
      exteriorPower.contraction ψ m (exteriorPowerStalkEquiv A gen hA (m + 1) x t) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    exteriorPowerStalkEquiv_stalkMapL_exteriorContraction_symm A gen hA φ m x ψ hψ
      (exteriorPowerStalkEquiv A gen hA (m + 1) x t)

end ContractionStalk

end SheafOfModules

/-! ### The quotient arrow of the filtration -/

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-! #### The stalk of the unit sheaf of modules, on germs -/

section UnitGerm

variable {X : TopCat.{u}} (Oc : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) (x : ↥X)

/-- **The identification of the stalk of the unit sheaf of modules with the stalk of the sheaf of
rings carries a germ to the germ of the same section.** This is the germ formula of
`LocallyFreeRank.unitStalkLEquiv` composed with that of
`SemilinearStalk.commStalkRingEquiv`, the two identifications
`DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv` is built from. -/
theorem unitStalkCommEquiv_germ (U : Opens ↥X) (hx : x ∈ U)
    (r : (SheafOfModules.unit (ringSheafOfComm Oc)).val.obj (op U)) :
    unitStalkCommEquiv Oc x
        (TopCat.Presheaf.germ (SheafOfModules.unit (ringSheafOfComm Oc)).val.presheaf U x hx r) =
      TopCat.Presheaf.germ Oc.obj U x hx r :=
  Eq.trans (congrArg (SemilinearStalk.commStalkRingEquiv Oc.obj x)
      (LocallyFreeRank.unitStalkLEquiv_germ
        (Oc.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x U hx r))
    (SemilinearStalk.commStalkRingEquiv_germ Oc.obj x U hx r)

end UnitGerm

/-! #### The contraction against the second arrow of the Euler sequence -/

end DCAG.AlgebraicGeometry.ProjEulerSequence

end
