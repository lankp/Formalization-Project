/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ClopenIdempotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections

/-!
# The idempotent of a clopen set

A clopen subset of a scheme is the locus where an idempotent global section, equal to `1` on it and
to `0` on its complement, does not vanish.

## Main results

* `AlgebraicGeometry.Scheme.exists_isIdempotentElem_basicOpen_eq`: the idempotent.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A clopen subset of a scheme is the nonvanishing locus of an idempotent global section. -/
theorem exists_isIdempotentElem_basicOpen_eq (U : Set X) (hU : IsClopen U) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ (X.basicOpen e : Set X) = U := by
  let V : X.Opens := ⟨U, hU.isOpen⟩
  let V' : X.Opens := ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  let W : ULift.{u} Bool → X.Opens := fun i ↦ if i.down then V else V'
  have hVV' : V ⊓ V' = ⊥ := Opens.ext (Set.inter_compl_self U)
  have hcover : ⊤ ≤ ⨆ i, W i := fun x _ ↦ by
    by_cases hx : x ∈ U
    · exact Opens.mem_iSup.2 ⟨⟨true⟩, hx⟩
    · exact Opens.mem_iSup.2 ⟨⟨false⟩, hx⟩
  have hdisj : ∀ i j, i ≠ j → W i ⊓ W j = ⊥ := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ hij <;> simp_all [W, inf_comm V']
  have hbij := DCAG.AlgebraicGeometry.ProperGeomConnected.bijective_piRestrict W hcover hdisj
  obtain ⟨e, he⟩ := hbij.2 fun i ↦ if i.down then 1 else 0
  have hres (i) : (X.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op).hom e =
      if i.down then 1 else 0 := congrFun he i
  have hW (i) : W i ⊓ X.basicOpen e = if i.down then W i else ⊥ := by
    refine (X.basicOpen_res e (homOfLE (le_top : W i ≤ ⊤)).op).symm.trans ?_
    refine (congrArg X.basicOpen (hres i)).trans ?_
    split_ifs <;> simp
  refine ⟨e, hbij.1 (funext fun i ↦ ?_), Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · by_cases hi : i.down <;> simp [hres i, hi]
  · by_contra h
    exact (hW ⟨false⟩).le ⟨h, hx⟩
  · exact ((hW ⟨true⟩).ge hx).2

end AlgebraicGeometry.Scheme
