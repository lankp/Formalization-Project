/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StandardCoverGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.SchemeReflect
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentLocal
public import Preliminaries.CohomologyOfSheaves.PushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import SchemeTheory.Schemes.PseudoCoherent.BasicOpenLocal

/-!
# Gluing relative pseudo-coherence along a standard affine open cover, Stacks 09VE

Let `f : X ⟶ S` be a morphism of affine schemes locally of finite type, let `E` be an object of
`D(𝒪_X)` and let `X = ⋃ X_{gⱼ}` be a standard affine open cover. Stacks 09VE says that the
equivalent conditions of Stacks 09VC hold for the pair `(X ⟶ S, E)` if and only if they hold for
each pair `(X_{gⱼ} ⟶ S, E|_{X_{gⱼ}})`.

The implication from the cover to `X` is proved here, granted the side condition of Stacks 09VA at
the intermediate schemes that occur; the converse implication is the second paragraph of Stacks
09VD, `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_basicOpen`.

## Main results

* `AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom.of_isZero`: a zero object of the derived
  category of `𝒪`-modules on a ringed space is `m`-pseudo-coherent for every `m`.

In namespace `AlgebraicGeometry.Scheme.Modules`:

* `isPseudoCoherentFrom_derivedRestrictModules_of_morphismRestrict`: the converse of
  `IsPseudoCoherentFromAfterPushforward.morphismRestrict` — the local condition of Stacks 09UI at
  the restricted closed immersion `i|_W : i⁻¹W ⟶ W` implies `m`-pseudo-coherence of `(Ri_*E)|_W`.

## Implementation notes

**The intermediate scheme `T` of the source's proof is not needed, and neither is the partition of
unity.** The source writes `1 = ∑ fᵢgᵢ` in `Γ(X, ⊤)`, forms the surjections
`R[xᵢ, yᵢ, zᵢ] ↠ R[xᵢ, yᵢ, zᵢ]/(∑ yᵢzᵢ - 1) ↠ Γ(X, ⊤)` and pushes `E` forward to
`T = Spec R[xᵢ, yᵢ, zᵢ]/(∑ yᵢzᵢ - 1)`, which it then covers by the opens `D(y_{i₀})`. None of that
is used below. Take *any* closed immersion `i : X ⟶ 𝔸ᴹ_S` factoring `f`
(`AlgebraicGeometry.exists_isClosedImmersion_affineSpace`). Since `i` is a closed immersion of
affine schemes, `i` is surjective on global sections, so each `gⱼ` lifts to a `yⱼ` on `𝔸ᴹ_S` with
`i⁻¹D(yⱼ) = X_{gⱼ}`. The opens `D(yⱼ)` therefore cover the image of `i`, and together with the open
complement of that image they cover `𝔸ᴹ_S`. Pseudo-coherence is local
(`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_restrict`), so it is enough to treat
each piece: on the complement of the image `Ri_*E` vanishes
(`AlgebraicGeometry.RingedSpace.isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot`), and
on `D(yⱼ)` it is the derived pushforward of `E|_{X_{gⱼ}}` along `i|_{D(yⱼ)}`.

**A defect in the source.** The proof of Stacks 09VE asserts that
`R[xᵢ, yᵢ, zᵢ, 1/y_{i₀}]/(∑ yᵢzᵢ - 1)` "is isomorphic to a polynomial ring over `R`". It is not:
taking one index and no `xᵢ` it is `R[y, y⁻¹]`, a Laurent extension, whose unit group is strictly
larger than that of `R` for `R` a field, while the units of a polynomial ring over a field are the
nonzero constants. What the source needs at that point is only that the equivalent conditions of
Stacks 09VC may be read off at a closed immersion into *that* scheme rather than into an affine
space, which is Stacks 09VC together with the side condition of Stacks 09VA; the argument below
takes that route and so does not depend on the false assertion. In the formulation here the scheme
in question is a standard open `D(y)` of an affine space over `S`, and all that is used about it is
that it is affine and locally of finite type over `S`.

**Why there are two side-condition hypotheses.** Stacks 09VE is stated without hypotheses, but its
proof applies Stacks 09VA twice, at two different kinds of closed immersion, and the side condition
of Stacks 09VA — that the pushforward of the structure sheaf be a pseudo-coherent module — is a
genuine condition on the source. Here those two kinds are: closed immersions `𝔸ᵃ_S ⟶ 𝔸ᵇ_S` of
affine spaces over `S`, which is the hypothesis of
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_of_fin`; and closed
immersions `D(y) ⟶ 𝔸ᴺ_S` of a standard open of an affine space over `S`, which is the hypothesis of
`AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_basicOpen`. Both are
asked for in exactly the shapes those results use, so that discharging them discharges the
hypotheses here with no restatement. No `stacks` attribute is placed for that reason: Stacks 09VE
itself carries neither hypothesis.

**The two vocabularies of restriction.** `AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι` and
`AlgebraicGeometry.RingedSpace.restrictModules` are *not* definitionally interchangeable — they are
two spellings of restriction to an open subscheme in two spellings of the category of
`𝒪`-modules — and the identification between them is not installed by typeclass synthesis. It is
not assumed here:
`AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor`, which is constructed at
the level of isomorphisms of functors rather than componentwise, is what crosses between them, and
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_derivedRestrictModules_of_morphismRestrict`
below is the only place the crossing is used.

**An expected linter finding.**
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_basicOpen` carries the
instance `[QuasiCompact f]` that Stacks 09VE's statement of the hypotheses includes and
that the proof does not use — it is automatic for a morphism of affine schemes. It is kept because
the statement is the contract, so `lake lint` reports one `unusedArguments` finding on this file;
the same pattern is already present at
`AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFrom`
(`library/SchemeTheory/MoreOnMorphisms/PseudoCoherent/Relative.lean`) and
`AlgebraicGeometry.AffineSpace.exists_isClosedImmersion_sum`
(`library/SchemeTheory/MoreOnMorphisms/PseudoCoherent/ClosedImmersion.lean`).

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`, which
is made a local instance; there is no global instance, so a user of these results makes the same
declaration.

## References

* [The Stacks Project, Lemma 36.61.5 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
* [The Stacks Project, Lemma 36.61.4 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 36.60.9 (09VA)](https://stacks.math.columbia.edu/tag/09VA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open scoped AlgebraicGeometry ZeroObject

universe d u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-! ### A zero object is pseudo-coherent -/

/-- Every term of the zero complex of `𝒪_X`-modules is a zero object. -/
private theorem isZero_X_zero {X : RingedSpace.{u, u}} {j : ℤ} :
    IsZero ((0 : CochainComplex (OXMod.{u, u} X) ℤ).X j) :=
  (HomologicalComplex.eval _ (ComplexShape.up ℤ) j).map_isZero (isZero_zero _)

/-- A complex of `𝒪_X`-modules all of whose terms are zero is `m`-pseudo-coherent for every `m`:
the zero complex is a strictly perfect approximation of it on all of `X`, since every cohomology
object in sight vanishes. -/
public theorem isPseudoCoherentComplexFrom_of_forall_isZero {X : RingedSpace.{u, u}}
    {K : CochainComplex (OXMod.{u, u} X) ℤ} (hK : ∀ j, IsZero (K.X j)) (m : ℤ) :
    IsPseudoCoherentComplexFrom K m := by
  intro x
  have hres : IsZero (restrictComplex K (⊤ : Opens X.carrier)) := by
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun j => ?_
    exact ((restrictModules X ⊤).isZero_obj (hK j)).eq_of_src _ _
  refine ⟨⊤, Opens.mem_top x, 0, isStrictlyPerfect_of_forall_isZero fun _ => isZero_X_zero, 0,
    fun j _ => ?_, ?_⟩
  · exact ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).isZero_obj
      (isZero_zero _)).isIso
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).isZero_obj hres) _
  · exact ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) m).isZero_obj hres).epi _

/-- **A zero object of `D(𝒪_X)` is `m`-pseudo-coherent, for every `m`.** It is represented by the
zero complex, which is `m`-pseudo-coherent by
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_forall_isZero`.

This is what makes the open complement of the closed image of a closed immersion harmless in a
local argument about a derived pushforward; compare
`AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_of_isZero`, which supplies the
same content in the shape of an approximation rather than of the predicate. -/
public theorem IsPseudoCoherentFrom.of_isZero {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] {E : DerivedCategory (OXMod.{u, u} X)}
    (hE : IsZero E) (m : ℤ) : IsPseudoCoherentFrom E m :=
  ⟨0, isPseudoCoherentComplexFrom_of_forall_isZero (X := X)
      (fun _ => isZero_X_zero) m,
    ⟨(DerivedCategory.Q.isZero_obj (isZero_zero _)).iso hE⟩⟩

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Restricting the target of a closed immersion, read backwards -/

/-- **The converse of
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict`.** Let
`i : Z ⟶ Y` be a closed immersion of schemes and let `W` be an open subscheme of `Y`. If the
derived pushforward of `E|_{i⁻¹W}` along the restricted closed immersion `i|_W : i⁻¹W ⟶ W` is
`m`-pseudo-coherent on `W`, then the restriction `(Ri_*E)|_W` is `m`-pseudo-coherent.

This is the proof of
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict` read in
the opposite direction: each of its steps is an isomorphism or an iff, namely the crossing
`AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor` between the two
vocabularies of restriction, the transport
`AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom.derivedPushforwardOXMod_congr` along the
identity of the two restricted morphisms, and the derived base-change square
`AlgebraicGeometry.RingedSpace.derivedRestrictPushforwardObjIso`. No pseudo-coherence theory is
involved, and neither half of Stacks 09VA is. -/
public theorem isPseudoCoherentFrom_derivedRestrictModules_of_morphismRestrict {Z Y : Scheme.{u}}
    (i : Z ⟶ Y) [IsClosedImmersion i] (W : Y.Opens) (E : DerivedCategory Z.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterPushforward (i ∣_ W)
      ((restrictFunctor (i ⁻¹ᵁ W).ι).mapDerivedCategory.obj E) m) :
    RingedSpace.IsPseudoCoherentFrom
        (X := Y.toRingedSpace.restrict W.isOpenEmbedding)
        ((RingedSpace.derivedRestrictModules Y.toRingedSpace W).obj
          ((RingedSpace.derivedPushforwardOXMod i.toLRSHom.toShHom
            (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)).obj E)) m := by
  have hi : Topology.IsClosedEmbedding i.toLRSHom.toShHom.hom.base :=
    DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i
  have hiW : Topology.IsClosedEmbedding (i ∣_ W).toLRSHom.toShHom.hom.base :=
    DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom (i ∣_ W)
  have k₁ : RingedSpace.IsPseudoCoherentFrom (X := W.toScheme.toRingedSpace)
      ((RingedSpace.derivedPushforwardOXMod (i ∣_ W).toLRSHom.toShHom hiW).obj
        ((restrictFunctor (i ⁻¹ᵁ W).ι).mapDerivedCategory.obj E)) m :=
    (isPseudoCoherentFromAfterPushforward_iff (i ∣_ W) _ m).mp h
  have k₂ := k₁.of_iso
    ((RingedSpace.derivedPushforwardOXMod (i ∣_ W).toLRSHom.toShHom hiW).mapIso
      ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor Z (i ⁻¹ᵁ W)).app E).symm)
  have k₃ := RingedSpace.IsPseudoCoherentFrom.derivedPushforwardOXMod_congr _ _
    (RingedSpace.restrictHom_eq_morphismRestrict' i W).symm hiW
    (RingedSpace.isClosedEmbedding_restrictHom i.toLRSHom.toShHom W hi) _ _ k₂
  exact k₃.of_iso
    (RingedSpace.derivedRestrictPushforwardObjIso i.toLRSHom.toShHom W hi E).symm

end AlgebraicGeometry.Scheme.Modules

end
