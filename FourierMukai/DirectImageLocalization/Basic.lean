/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Defs
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.ConservativeFunctor
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientZero

/-!
# The functor on the quotient by the kernel of a direct image is conservative

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `T ⊆ |X|` a closed subset.
The functor `Φ^T_f` from the quotient of `D^b_{coh,|f|⁻¹(T)}(Y)` by the kernel of `Rf_*` to
`D^b_{coh,T}(X)` sends no nonzero object to zero.  So it reflects isomorphisms, and it is faithful
if it is full.

## Main results

* `FourierMukai.DirectImageLocalization.kernel_supportedPush`: the kernel of `Rf_*` as a functor to
  `D^b_{coh,T}(X)`.
* `FourierMukai.DirectImageLocalization.kernel_quotientPush_le_isZero`: the kernel is zero.
* `FourierMukai.DirectImageLocalization.reflectsIsomorphisms_quotientPush`.
* `FourierMukai.DirectImageLocalization.faithful_quotientPush_of_full`.

## References

* [Lan26m] P. Lank, Lemma 2.13.

## Tags

derived direct image, Verdier quotient, conservative functor
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T)

/-- The direct image on the supported categories sends an object to zero if and only if it lies in
the kernel. -/
theorem kernel_supportedPush : (supportedPush f hX hf hT).kernel = supportedKernel f T := by
  ext A
  exact ⟨(DbCohSupported X T).ι.map_isZero, fun hA ↦ IsZero.of_full_of_faithful_of_isZero
    (DbCohSupported X T).ι ((supportedPush f hX hf hT).obj A) hA⟩

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), the first claim: the functor `Φ^T_f`
sends no nonzero object to zero.

Source statement: "In the situation of [Definition 2.12], $\Phi^T_f$ kills no nonzero object." -/
@[paper Lan26m "lem:preliminaries-phi-conservative" "(kernel)"]
theorem kernel_quotientPush_le_isZero : (quotientPush f hX hf hT).kernel ≤ IsZero := by
  intro K hK
  have := Localization.essSurj (toSupportedQuotient f T) (supportedKernel f T).trW
  let e := (toSupportedQuotient f T).objObjPreimageIso K
  have hA : (supportedPush f hX hf hT).kernel ((toSupportedQuotient f T).objPreimage K) :=
    (hK.of_iso ((quotientPush f hX hf hT).mapIso e)).of_iso
      ((quotientPushIso f hX hf hT).symm.app _)
  rw [kernel_supportedPush] at hA
  exact (((supportedKernel f T).isZero_trW_Q_obj_iff _).2 hA).of_iso e.symm

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), the second claim: the functor `Φ^T_f`
reflects isomorphisms.

Source statement: "Hence, it reflects isomorphisms." -/
@[paper Lan26m "lem:preliminaries-phi-conservative" "(isomorphisms)"]
instance reflectsIsomorphisms_quotientPush : (quotientPush f hX hf hT).ReflectsIsomorphisms :=
  Functor.reflectsIsomorphisms_of_kernel_le_isZero _ (kernel_quotientPush_le_isZero f hX hf hT)

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), the third claim: the functor `Φ^T_f` is
faithful if it is full.

Source statement: "Moreover, if it is full, then it is fully faithful." -/
@[paper Lan26m "lem:preliminaries-phi-conservative" "(full)"]
theorem faithful_quotientPush_of_full [(quotientPush f hX hf hT).Full] :
    (quotientPush f hX hf hT).Faithful :=
  (quotientPush f hX hf hT).faithful_of_full_of_reflectsIsomorphisms

end FourierMukai.DirectImageLocalization
