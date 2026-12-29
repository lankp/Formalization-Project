/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank89/IdealSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Regular
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PicardSchemesOfCurves.SmoothCurveLocalDimension
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# The stalk of an ideal sheaf, and the ideal sheaf of a reduced closed point

`AlgebraicGeometry.IdealSheafData.stalk I x` is the ideal of the local ring `𝒪_{X,x}` generated
by the sections of the quasi-coherent ideal sheaf `I`. At an affine open neighbourhood it is the
image of `I.ideal U` under the germ map, which is
`AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ`; this file computes it further: it is the
unit ideal exactly off the support of `I`, and for a closed immersion it is the kernel of the map
on stalks.

The reduced closed point `x` of a scheme `X` gives such an ideal sheaf,
`Scheme.IdealSheafData.vanishingIdeal {x}`, and the second half of the file identifies it: on an
affine open it is the prime of `x`, its stalk at `x` is the maximal ideal, and its inverse image
along `X.fromSpecStalk x` is the ideal of the closed point of `Spec 𝒪_{X,x}`. The last of these
is what lets a statement about a closed point of a scheme be transported to the local ring at
that point, and the transport needs that `X.fromSpecStalk x` is flat and a monomorphism, both of
which are proved here.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support`: the stalk is the unit
  ideal exactly off the support.
* `AlgebraicGeometry.isIso_stalkMap_of_flat_preimmersion`: a flat preimmersion is an
  isomorphism on local rings.
* `AlgebraicGeometry.isRegular_of_stalks` and `AlgebraicGeometry.isRegular_of_iso`: regularity
  of a locally Noetherian scheme is a condition on its local rings, hence invariant under
  isomorphism.

## Implementation notes

The stalk is defined as a supremum over all affine opens containing the point, so computing it on
one affine open needs a cofinality argument: two affine opens containing `x` share a basic open
containing `x` (`AlgebraicGeometry.exists_basicOpen_le_affine_inter`), and the ideals of an ideal
sheaf are compatible with restriction, so every term of the supremum is dominated by the one
chosen.

`AlgebraicGeometry.isIso_pullback_snd_of_factorization` is the categorical fact behind both
`AlgebraicGeometry.ker_comap_of_factorization` and
`AlgebraicGeometry.exists_comapIso_of_isPullback_of_factorization`: a base change along a
monomorphism which the other leg factors through is an isomorphism. It is stated for an arbitrary
category with pullbacks rather than for schemes, since nothing about schemes enters.

`AlgebraicGeometry.vanishingIdeal_singleton_ideal` identifies `PrimeSpectrum.vanishingIdeal` of
the preimage of `{x}` in the affine chart with the prime of `x`. The preimage is computed as a
singleton by injectivity of `IsAffineOpen.fromSpec`, and the resulting equality of ideals is then
transported by `congrArg` rather than by `rw`: the two sides are definitionally the ideal of a
`PrimeSpectrum` point but not syntactically so, and a `change` to the `vanishingIdeal` spelling
followed by a rewrite needs reducible unfolding of `IsAffineOpen.primeIdealOf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace IdealSheafData

/-- The stalk of an ideal sheaf is the unit ideal exactly at the points outside its support. -/
theorem stalk_eq_top_iff_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalk I x = ⊤ ↔ x ∉ I.support := by
  have hle : stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔ x ∈ I.support := by
    have key : ∀ (U : X.affineOpens) (hxU : x ∈ U.1) (s : Γ(X, U.1)),
        (X.presheaf.germ U.1 x hxU).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
          x ∉ X.basicOpen s := fun U hxU s ↦ by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Scheme.mem_basicOpen X s x hxU]
    simp only [stalk, iSup_le_iff, Scheme.IdealSheafData.mem_support_iff, Scheme.mem_zeroLocus_iff]
    constructor
    · intro h U s hs
      by_cases hxU : x ∈ U.1
      · exact (key U hxU s).mp (h U hxU (Ideal.mem_map_of_mem _ hs))
      · exact fun hbasic ↦ hxU (X.basicOpen_le s hbasic)
    · intro h U hx
      rw [Ideal.map_le_iff_le_comap]
      exact fun s hs ↦ (key U hx s).mpr (h U s hs)
  rw [← hle]
  refine ⟨fun h hle' ↦ ?_, fun h ↦ not_not.mp fun hne ↦ h (IsLocalRing.le_maximalIdeal hne)⟩
  rw [h, top_le_iff] at hle'
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle'

end IdealSheafData

/-- A flat preimmersion induces isomorphisms on local rings: the induced map is surjective
because the morphism is a preimmersion, and injective because a flat local homomorphism is
faithfully flat. -/
theorem isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [IsPreimmersion f] (x : X) : IsIso (f.stalkMap x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (Flat.iff_flat_stalkMap f).mp ‹Flat f› x
  have : IsLocalHom
      (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) := by
    change IsLocalHom (f.stalkMap x).hom
    infer_instance
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    FaithfulSMul.algebraMap_injective _ _
  have hsurj : Function.Surjective (f.stalkMap x).hom := Scheme.Hom.stalkMap_surjective f x
  exact (ConcreteCategory.isIso_iff_bijective (f.stalkMap x)).mpr ⟨hinj, hsurj⟩

/-- A locally Noetherian scheme all of whose local rings are regular is regular. -/
theorem isRegular_of_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) : IsRegular X := by
  have he : IsRegular X ↔ IsLocallyNoetherian X ∧
      ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := (isRegular_tfae X).out 1 2
  exact he.mpr ⟨inferInstance, h⟩

/-- Regularity of a locally Noetherian scheme transports along an isomorphism. -/
theorem isRegular_of_iso {X Y : Scheme.{u}} [IsLocallyNoetherian X] (e : X ≅ Y)
    (hY : IsRegular Y) : IsRegular X := by
  apply isRegular_of_stalks
  intro x
  have := AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk hY (e.hom x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv

end AlgebraicGeometry

end
