/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Relative ampleness of the pullback under an immersion

Let `f : X ⟶ S` be a quasi-compact morphism and `i : X ⟶ P` an immersion over `S`. The pullback
under `i` of a module ample relative to `S` is ample relative to `f`. For a projective bundle `P`
over `S` with the module `𝒪(1)` this is the relative ampleness of relatively very ample modules.

## Main results

* `DCAG.RelativeVeryAmple.isRelativelyAmple_of_hasRelativeTwistImmersion`: such a pullback is ample
  relative to `f`.
* `DCAG.RelativeVeryAmple.isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule`: it
  suffices that a positive tensor power is such a pullback.

## References

* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VU](https://stacks.math.columbia.edu/tag/01VU)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [EGA II, Proposition 4.6.2]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeVeryAmple

/-- Let `i : X ⟶ P` be an immersion and `W` an open of `P` with `i⁻¹(W)` quasi-compact. If `M` is
ample on `W`, a module isomorphic to `i^* M` is ample on `i⁻¹(W)`. -/
theorem isAmple_restrict_of_immersion {X P : Scheme.{u}} (i : X ⟶ P) [IsImmersion i]
    (W : P.Opens) (M : P.Modules) [IsInvertibleModule P M] (L : X.Modules) [IsInvertibleModule X L]
    (e : L ≅ (modulePullback i.toLRSHom.toShHom).obj M)
    (hW : IsAmple W.toScheme ((modulePullback W.ι.toLRSHom.toShHom).obj M))
    (hc : CompactSpace (i ⁻¹ᵁ W).toScheme) :
    IsAmple (i ⁻¹ᵁ W).toScheme
      ((modulePullback (i ⁻¹ᵁ W).ι.toLRSHom.toShHom).obj L) := by
  refine (isAmple_congr _ _
    (hN' := DCAG.InvertiblePullback.isInvertibleModule_pullback (i ∣_ W) _)
    ((modulePullback (i ⁻¹ᵁ W).ι.toLRSHom.toShHom).mapIso e ≪≫
      restrictPullbackIso i W M)).mpr ?_
  exact DCAG.SectionExtension.isAmple_pullbackModule (i ∣_ W) _ hW
    (Or.inr (Or.inl ⟨hc, inferInstance⟩))

/-- Let `f : X ⟶ S` be quasi-compact. The pullback under an immersion `X ⟶ P` over `S` of a module
ample relative to `P ⟶ S` is ample relative to `f` (compare Stacks 01VN, where `P` is a projective
bundle and the module is `𝒪(1)`). -/
theorem isRelativelyAmple_of_hasRelativeTwistImmersion {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (hf : QuasiCompact f)
    (h : HasRelativeTwistImmersion f L) : DCAG.RelativeAmple.IsRelativelyAmple f L := by
  obtain ⟨P, p, M, hM, i, him, hover, hMample, ⟨e⟩⟩ := h
  let _ : IsInvertibleModule P M := hM
  let _ : IsImmersion i := him
  subst hover
  refine ⟨hf, fun V hV => ?_⟩
  exact isAmple_restrict_of_immersion i (p ⁻¹ᵁ V) M L e (hMample.2 V hV)
    (isCompact_iff_compactSpace.mp (quasiCompact_iff_forall_isAffineOpen.mp hf V hV))

/-- Let `f : X ⟶ S` be quasi-compact. If a positive tensor power of `L` is the pullback under an
immersion `X ⟶ P` over `S` of a module ample relative to `P ⟶ S`, then `L` is ample relative to `f`
(compare Stacks 01VU, (2) ⇒ (1)). -/
theorem isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule {X S : Scheme.{u}}
    (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L] (hf : QuasiCompact f)
    (h : ∃ d : ℕ, 1 ≤ d ∧ HasRelativeTwistImmersion f (tensorPowModule X L (d : ℤ))) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  obtain ⟨d, hd, hVA⟩ := h
  exact isRelativelyAmple_of_isRelativelyAmple_tensorPowModule f L d hd
    (isRelativelyAmple_of_hasRelativeTwistImmersion f _ hf hVA)

end DCAG.RelativeVeryAmple

end
