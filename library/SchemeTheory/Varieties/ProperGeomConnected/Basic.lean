/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperGeomConnected/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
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
public import Preliminaries.Topology.Noetherian.Defs
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Local
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.Schemes.ClopenIdempotent
import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibres of `X ⟶ Spec Γ(X, ⊤)` for `X` proper over a field

Let `X` be a scheme proper over a field. The canonical morphism `X ⟶ Spec Γ(X, ⊤)` is surjective
with connected fibres.

## Main results

In the namespace `DCAG.AlgebraicGeometry.ProperGeomConnected`:

* `isConnected_preimage_singleton_toSpecΓ`: every fibre of `X ⟶ Spec Γ(X, ⊤)` is connected.
* `connectedSpace_of_isProper_of_isIdempotentElem`: `X` is connected if `0` and `1` are the only
  idempotents of `Γ(X, ⊤)`.
* `surjective_toSpecΓ`: the morphism `X ⟶ Spec Γ(X, ⊤)` is surjective.

## References

* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ProperGeomConnected

/-- The connected components of a space with finitely many of them are open. -/
theorem isOpen_connectedComponent_of_finite {α : Type*} [TopologicalSpace α]
    [Finite (ConnectedComponents α)] (x : α) : IsOpen (connectedComponent x) :=
  (isClopen_connectedComponent_of_finite_connectedComponents x).isOpen

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Let `X` be a scheme with finitely many connected components such that `Spec Γ(X, ⊤)` is totally
disconnected. The nonempty fibres of `X ⟶ Spec Γ(X, ⊤)` are the connected components of `X`. -/
private lemma preimage_singleton_toSpecΓ_eq_connectedComponent [Finite (ConnectedComponents X)]
    [TotallyDisconnectedSpace (Spec Γ(X, ⊤))] (x : X) :
    X.toSpecΓ ⁻¹' {X.toSpecΓ x} = connectedComponent x := by
  apply subset_antisymm
  · obtain ⟨e, -, he⟩ := X.exists_isIdempotentElem_basicOpen_eq (connectedComponent x)
      (isClopen_connectedComponent_of_finite_connectedComponents x)
    have hmem (y : X) : y ∈ connectedComponent x ↔ X.toSpecΓ y ∈ PrimeSpectrum.basicOpen e := by
      rw [← he, SetLike.mem_coe, ← Scheme.toSpecΓ_preimage_basicOpen]
      exact Scheme.Hom.mem_preimage _
    intro y hy
    exact (hmem y).mpr (hy ▸ (hmem x).mp mem_connectedComponent)
  · exact fun y hy ↦ isPreconnected_connectedComponent.image _ X.toSpecΓ.continuous.continuousOn
      |>.subsingleton ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponent, rfl⟩

/-- Let `X` be a scheme whose space is Noetherian and whose ring of global sections is integral over
a field. The fibres of `X ⟶ Spec Γ(X, ⊤)` are connected. -/
theorem isConnected_preimage_singleton_toSpecΓ_of_integral [NoetherianSpace X]
    (φ : k →+* Γ(X, ⊤)) (hφ : φ.IsIntegral) (s : Spec Γ(X, ⊤)) :
    _root_.IsConnected (X.toSpecΓ ⁻¹' {s}) := by
  have := DCAG.RingTheory.IntegralOverField.krullDimLE_zero_of_isIntegral φ hφ
  have hmax (I : Ideal Γ(X, ⊤)) (hI : I.IsPrime) : I.IsMaximal := inferInstance
  have : T2Space (Spec Γ(X, ⊤)) := ((spec_profinite_tfae Γ(X, ⊤)).out 6 2).mp hmax
  have : TotallyDisconnectedSpace (Spec Γ(X, ⊤)) :=
    ((spec_profinite_tfae Γ(X, ⊤)).out 6 3).mp hmax
  have hd : DenseRange X.toSpecΓ := X.toSpecΓ.denseRange
  obtain ⟨x, rfl⟩ : s ∈ Set.range X.toSpecΓ := by
    rw [← (isCompact_range X.toSpecΓ.continuous).isClosed.closure_eq]
    exact hd s
  have := NoetherianSpace.finite_connectedComponents X
  rw [preimage_singleton_toSpecΓ_eq_connectedComponent]
  exact isConnected_connectedComponent

/-- The global sections of a scheme proper over a field are integral over the field. -/
theorem isIntegral_toSpecΓ_algebraMap (f : X ⟶ Spec (.of k)) [IsProper f] :
    (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom : k →+* Γ(X, ⊤)).IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

/-- The space of a scheme proper over a field is Noetherian. -/
theorem noetherianSpace_of_isProper (f : X ⟶ Spec (.of k)) [IsProper f] :
    NoetherianSpace X := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := ⟨⟩
  infer_instance

/-- For `X` proper over a field, the fibres of `X ⟶ Spec Γ(X, ⊤)` are connected. -/
theorem isConnected_preimage_singleton_toSpecΓ (f : X ⟶ Spec (.of k)) [IsProper f]
    (s : Spec Γ(X, ⊤)) : _root_.IsConnected (X.toSpecΓ ⁻¹' {s}) :=
  have := noetherianSpace_of_isProper f
  isConnected_preimage_singleton_toSpecΓ_of_integral _ (isIntegral_toSpecΓ_algebraMap f) s

/-- A scheme proper over a field is connected if its ring of global sections is nontrivial and has
no idempotents other than `0` and `1`. -/
@[ega "III 7.8.6.1" "special case"]
theorem connectedSpace_of_isProper_of_isIdempotentElem {L : Type u} [Field L] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of L)) [IsProper g] [Nontrivial Γ(Y, ⊤)]
    (hidem : ∀ e : Γ(Y, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace Y := by
  have : Subsingleton (Spec Γ(Y, ⊤)) :=
    DCAG.RingTheory.IntegralOverField.subsingleton_primeSpectrum_of_isIntegral _
      (isIntegral_toSpecΓ_algebraMap g) hidem
  obtain ⟨s⟩ : Nonempty (PrimeSpectrum Γ(Y, ⊤)) := inferInstance
  have hall : Y.toSpecΓ ⁻¹' {(s : Spec Γ(Y, ⊤))} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [connectedSpace_iff_univ, ← hall]
  exact isConnected_preimage_singleton_toSpecΓ g _

/-- For `X` proper over a field, the morphism `X ⟶ Spec Γ(X, ⊤)` is surjective. -/
theorem surjective_toSpecΓ (f : X ⟶ Spec (.of k)) [IsProper f] :
    Function.Surjective X.toSpecΓ.base := fun s ↦
  (isConnected_preimage_singleton_toSpecΓ f s).nonempty

end DCAG.AlgebraicGeometry.ProperGeomConnected
