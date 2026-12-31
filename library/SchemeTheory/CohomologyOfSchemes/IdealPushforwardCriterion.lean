/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealPushforwardCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction

/-!
# Properties of coherent modules and ideals of integral closed subschemes

Let `X` be a Noetherian scheme.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent`: a property of the zero module
  and of the direct images of the quasi-coherent ideals of the integral closed subschemes which is
  stable under extensions holds for all coherent modules on `X`.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

/-- **Stacks 01YG.** Let `P` be a property of the coherent modules on a Noetherian scheme `X` which
holds for the zero module and for the direct images of the quasi-coherent ideals of the integral
closed subschemes, and is stable under extensions. Then `P` holds for all coherent modules. -/
@[stacks 01YG]
public theorem property_of_isCoherent (X : Scheme.{u}) [IsNoetherian X]
    (P : X.Modules → Prop) (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      _root_.SheafOfModules.IsCoherent S.X₁ → _root_.SheafOfModules.IsCoherent S.X₂ →
      _root_.SheafOfModules.IsCoherent S.X₃ → P S.X₁ → P S.X₃ → P S.X₂)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsQuasicoherent →
      P ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)) :
    ∀ F : X.Modules, _root_.SheafOfModules.IsCoherent F → P F := by
  intro F hF
  have h (V : Subobject F) (hV : Relation.ReflTransGen IsIntegralIdealStep ⊥ V) :
      P (V : X.Modules) := by
    induction hV with
    | refl =>
      exact property_of_iso P hzero hext (isZero_terminal.iso
        ((isZero_zero _).of_iso Subobject.botCoeIsoZero)) isCoherent_terminal hzero
    | @tail V W hV hs ih =>
      have hVc := isCoherent_of_chain hV
      have hWc := isCoherent_of_chain (hV.tail hs)
      obtain ⟨h, Z, i, _, _, I, hI, -, ⟨e⟩⟩ := hs
      have hc := DCAG.SheafOfModules.isCoherent_cokernel (Subobject.ofLE V W h)
      exact hext _ (shortExact_cokernel (Subobject.ofLE V W h)) hVc hWc hc ih
        (property_of_iso P hzero hext e.symm (@isCoherent_of_iso _ _ _ _ _ e.symm hc)
          (hideal i I (SheafOfModules.isQuasicoherent_of_isCoherent _)))
  have hF := hasIntegralFiltration F
  exact property_of_iso P hzero hext (asIso (⊤ : Subobject F).arrow) (isCoherent_of_chain hF)
    (h ⊤ hF)

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
