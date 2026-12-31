/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomCoherent/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Quasi-coherence of the sheaf-hom of modules on a scheme

Let `X` be a scheme and let `F`, `G` be `𝒪_X`-modules with `F` of finite presentation and `G`
quasi-coherent. Then `SheafHom(F, G)` is quasi-coherent ([Stacks, Tag 01CQ]).

## Main results

* `AlgebraicGeometry.isQuasicoherent_of_locally_isoKernel`: a module which is locally a kernel of a
  morphism between finite direct sums of copies of a quasi-coherent module is quasi-coherent
* `AlgebraicGeometry.sheafHom_isQuasicoherent`: on a scheme, the sheaf-hom `SheafHom(F, G)` from a
  module of finite presentation into a quasi-coherent module is quasi-coherent

## References

* [Stacks Project, Tag 0AXZ](https://stacks.math.columbia.edu/tag/0AXZ)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.InternalHom

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Quasi-coherence of modules on a scheme is transported along isomorphisms. -/
private theorem isQuasicoherent_of_iso {Y : Scheme.{u}} {M N : SheafOfModules Y.ringCatSheaf}
    (e : M ≅ N) (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e h

/-- A finite direct sum of copies of a quasi-coherent module on a scheme is quasi-coherent. -/
theorem isQuasicoherent_finCoprod {m : ℕ} (Q : X.Modules) [Q.IsQuasicoherent] :
    (∐ fun _ : Fin m => Q).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_colimit
    (Discrete.functor fun _ : Fin m => Q) fun _ => inferInstanceAs Q.IsQuasicoherent

/-- A finite direct sum of copies of the restriction of a quasi-coherent module to an open is
quasi-coherent on the open subscheme. -/
theorem isQuasicoherent_overEquiv_finCoprod (U : X.Opens) (G : X.Modules) [G.IsQuasicoherent]
    (m : ℕ) :
    ((Scheme.Modules.overEquiv U).functor.obj (∐ fun _ : Fin m => G.over U)).IsQuasicoherent := by
  have hG : ((Scheme.Modules.overEquiv U).functor.obj (G.over U)).IsQuasicoherent :=
    isQuasicoherent_of_iso ((Scheme.Modules.overFunctorEquiv U).app G).symm inferInstance
  exact isQuasicoherent_of_iso
    (PreservesCoproduct.iso (Scheme.Modules.overEquiv U).functor
      (fun _ : Fin m => G.over U)).symm
    (isQuasicoherent_finCoprod _)

/-- The slice-site reading of a kernel of a morphism between finite direct sums of copies of a
quasi-coherent module is quasi-coherent on the open subscheme. -/
theorem isQuasicoherent_overEquiv_kernel (U : X.Opens) (G : X.Modules) [G.IsQuasicoherent]
    {m n : ℕ} (f : (∐ fun _ : Fin m => G.over U) ⟶ (∐ fun _ : Fin n => G.over U)) :
    ((Scheme.Modules.overEquiv U).functor.obj (kernel f)).IsQuasicoherent := by
  have := isQuasicoherent_overEquiv_finCoprod U G m
  have := isQuasicoherent_overEquiv_finCoprod U G n
  exact isQuasicoherent_of_iso
    (PreservesKernel.iso (Scheme.Modules.overEquiv U).functor f).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel
      ((Scheme.Modules.overEquiv U).functor.map f))

/-- A module which is locally a kernel of a morphism between finite direct sums of copies of a
quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherent_of_locally_isoKernel (H G : X.Modules) [G.IsQuasicoherent]
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (m n : ℕ)
      (f : (∐ fun _ : Fin m => G.over U) ⟶ (∐ fun _ : Fin n => G.over U)),
      Nonempty (H.over U ≅ kernel f)) : H.IsQuasicoherent := by
  have key : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ (H.restrict U.ι).IsQuasicoherent := by
    intro x
    obtain ⟨U, hxU, m, n, f, ⟨e⟩⟩ := h x
    exact ⟨U, hxU, isQuasicoherent_of_iso ((Scheme.Modules.overFunctorEquiv U).app H)
      (isQuasicoherent_of_iso ((Scheme.Modules.overEquiv U).functor.mapIso e).symm
        (isQuasicoherent_overEquiv_kernel U G f))⟩
  choose U hU hqc using key
  exact DCAG.Modules.isQuasicoherent_of_restrict H U
    (le_antisymm le_top fun x _ => Opens.mem_iSup.mpr ⟨x, hU x⟩) hqc

/-- On a scheme, the sheaf-hom `SheafHom(F, G)` from a module of finite presentation into a
quasi-coherent module is quasi-coherent. -/
@[stacks 0AXZ "quasi-coherence"]
theorem sheafHom_isQuasicoherent (F G : X.Modules)
    [F.IsFinitePresentation] [G.IsQuasicoherent] :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
      (sheafInternalHom (spaceRingedSite X.sheaf) F G) := by
  let : SheafOfModules.IsFinitePresentation
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (spaceRingedSite X.sheaf).O)) F :=
    ‹F.IsFinitePresentation›
  exact isQuasicoherent_of_locally_isoKernel _ G
    (exists_locally_isoKernel_sheafInternalHom X.sheaf F G)

end AlgebraicGeometry

end
