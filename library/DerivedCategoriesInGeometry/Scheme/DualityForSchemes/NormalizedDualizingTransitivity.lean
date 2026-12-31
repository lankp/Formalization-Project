/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NormalizedDualizingTransitivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeCategory
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Upper shriek formalisms and normalization

Let `S` be a Noetherian scheme with a complex `ω_S^•` and `X` of finite type over `S`. On an open
`U` of `X` that is separated over `S` the local model of a normalized dualizing complex is `(U →
S)^! ω_S^•`. The functors `f^!`, their composition isomorphisms and the associativity of these are a
parameter here.

## Main definitions

* `DCAG.Duality.IsShriekable`: separated morphisms of finite type with Noetherian target.
* `DCAG.Duality.IsFiniteTypeOverNoetherian`: schemes of finite type over a Noetherian base.
* `DCAG.Duality.UpperShriek`: functors `f^!` for shriekable `f`, with composition isomorphisms and
  a unit `(𝟙_X)^! ≅ 𝟭` that are associative and unital.
* `DCAG.Duality.UpperShriek.restrictLocalIso`: restriction of an isomorphism `K|_U ≅ (U → S)^!
  ω_S^•` to a smaller open.

## References

* [Stacks Project, Tag 0AU5](https://stacks.math.columbia.edu/tag/0AU5)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATY](https://stacks.math.columbia.edu/tag/0ATY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v v' w w'

namespace DCAG.Duality

/-- A morphism is shriekable if it is separated and of finite type and its target is Noetherian;
these are the morphisms with an upper shriek functor ([Stacks, Tag 0A9Y]). -/
structure IsShriekable {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- The target is Noetherian, so that `f` admits a compactification. -/
  target_noetherian : AlgebraicGeometry.IsNoetherian Y
  /-- The morphism is separated and of finite type. -/
  separatedFiniteType : isSeparatedFiniteType f

/-- A scheme of finite type over a Noetherian base, not necessarily separated ([Stacks, Tag 0AU5]).
-/
structure IsFiniteTypeOverNoetherian {X S : Scheme.{u}} (p : X ⟶ S) : Prop where
  /-- The base is Noetherian. -/
  base_noetherian : AlgebraicGeometry.IsNoetherian S
  /-- The structure morphism is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType p
  /-- The structure morphism is quasi-compact. -/
  quasiCompact : QuasiCompact p

namespace IsShriekable

variable {X Y Z : Scheme.{u}}

/-- A shriekable morphism is separated. -/
theorem isSeparated {f : X ⟶ Y} (hf : IsShriekable f) : IsSeparated f :=
  hf.separatedFiniteType.1.1

/-- A shriekable morphism is locally of finite type. -/
theorem locallyOfFiniteType {f : X ⟶ Y} (hf : IsShriekable f) : LocallyOfFiniteType f :=
  hf.separatedFiniteType.1.2

/-- A shriekable morphism is quasi-compact. -/
theorem quasiCompact {f : X ⟶ Y} (hf : IsShriekable f) : QuasiCompact f :=
  hf.separatedFiniteType.2

/-- Shriekability transports along an equality of morphisms. -/
theorem of_eq {f g : X ⟶ Y} (e : f = g) (hf : IsShriekable f) : IsShriekable g := e ▸ hf

/-- The source of a shriekable morphism is Noetherian. -/
theorem source_noetherian {f : X ⟶ Y} (hf : IsShriekable f) :
    AlgebraicGeometry.IsNoetherian X :=
  let := hf.target_noetherian
  let := hf.locallyOfFiniteType
  let := hf.quasiCompact
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }

/-- Shriekable morphisms are closed under composition. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsShriekable f) (hg : IsShriekable g) :
    IsShriekable (f ≫ g) :=
  let := hf.isSeparated
  let := hf.locallyOfFiniteType
  let := hf.quasiCompact
  let := hg.isSeparated
  let := hg.locallyOfFiniteType
  let := hg.quasiCompact
  { target_noetherian := hg.target_noetherian
    separatedFiniteType := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ }

end IsShriekable

namespace IsFiniteTypeOverNoetherian

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- A scheme of finite type over a Noetherian base is Noetherian. -/
@[ega "IV 1.5.3"]
theorem source_noetherian (hp : IsFiniteTypeOverNoetherian p) :
    AlgebraicGeometry.IsNoetherian X :=
  let := hp.base_noetherian
  let := hp.locallyOfFiniteType
  let := hp.quasiCompact
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }

/-- An open subscheme of a scheme of finite type over a Noetherian base is Noetherian. -/
theorem opens_noetherian (hp : IsFiniteTypeOverNoetherian p) (U : X.Opens) :
    AlgebraicGeometry.IsNoetherian U.toScheme :=
  let := hp.source_noetherian
  let : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  { toIsLocallyNoetherian := inferInstance
    toCompactSpace := inferInstance }

/-- The inclusion of an open subscheme is shriekable. -/
theorem isShriekable_ι (hp : IsFiniteTypeOverNoetherian p) (U : X.Opens) :
    IsShriekable (U.ι : U.toScheme ⟶ X) :=
  let := hp.source_noetherian
  let : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  { target_noetherian := hp.source_noetherian
    separatedFiniteType :=
      ⟨⟨inferInstance, inferInstance⟩, quasiCompact_of_noetherianSpace_source _⟩ }

/-- The inclusion of an open subscheme into a larger one is shriekable. -/
theorem isShriekable_homOfLE (hp : IsFiniteTypeOverNoetherian p) {W U : X.Opens} (h : W ≤ U) :
    IsShriekable (X.homOfLE h) :=
  let := hp.source_noetherian
  let : NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  { target_noetherian := hp.opens_noetherian U
    separatedFiniteType :=
      ⟨⟨inferInstance, inferInstance⟩, quasiCompact_of_noetherianSpace_source _⟩ }

/-- If `U` is an open subscheme with shriekable structure morphism to the base, so is every open `W
≤ U`. -/
theorem isShriekable_le (hp : IsFiniteTypeOverNoetherian p) {W U : X.Opens} (h : W ≤ U)
    (hU : IsShriekable (U.ι ≫ p)) : IsShriekable (W.ι ≫ p) :=
  IsShriekable.of_eq (by rw [← Category.assoc, X.homOfLE_ι])
    ((hp.isShriekable_homOfLE h).comp hU)

end IsFiniteTypeOverNoetherian

variable (𝒟 : Scheme.{u} → Type v) [∀ X : Scheme.{u}, Category.{v'} (𝒟 X)]

/-- An *upper shriek formalism* on a family of categories `𝒟` indexed by schemes: a functor `f^! : 𝒟
Y ⥤ 𝒟 X` for every shriekable `f : X ⟶ Y`, an isomorphism `k^! ≅ f^! ∘ g^!` for every factorization
`k = g ∘ f` and an isomorphism `(𝟙_X)^! ≅ 𝟭`, with the associativity and the two unit laws of a
pseudo-functor ([Stacks, Tag 0A9Y], [Stacks, Tag 0ATX], [Stacks, Tag 0ATY]).
The factorization is an equation, so that associativity needs no transport along the associativity
of composition. -/
structure UpperShriek where
  /-- The upper shriek functor `f^!`, [Stacks, Tag 0A9Y]. -/
  shriek {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsShriekable f) : 𝒟 Y ⥤ 𝒟 X
  /-- The canonical comparison `k^! ≅ f^! ∘ g^!` attached to a factorization `k = g ∘ f`,
  [Stacks, Tag 0ATX]. -/
  factorIso {W X Y : Scheme.{u}} {f : W ⟶ X} {g : X ⟶ Y} {k : W ⟶ Y} (e : f ≫ g = k)
    (hf : IsShriekable f) (hg : IsShriekable g) (hk : IsShriekable k) :
    shriek k hk ≅ shriek g hg ⋙ shriek f hf
  /-- The comparisons are associative: for a triple composite `k = h ∘ g ∘ f`, splitting off
  `f` first and splitting off `h` first give the same isomorphism `k^! ≅ f^! ∘ g^! ∘ h^!`.
  This is the coherence of [Stacks, Tag 0ATY]. -/
  factorIso_assoc {W X Y Z : Scheme.{u}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {fg : W ⟶ Y}
    {gh : X ⟶ Z} {k : W ⟶ Z} (efg : f ≫ g = fg) (egh : g ≫ h = gh) (ek : fg ≫ h = k)
    (ek' : f ≫ gh = k) (hf : IsShriekable f) (hg : IsShriekable g) (hh : IsShriekable h)
    (hfg : IsShriekable fg) (hgh : IsShriekable gh) (hk : IsShriekable k) (K : 𝒟 Z) :
    (factorIso ek' hf hgh hk).hom.app K ≫
        (shriek f hf).map ((factorIso egh hg hh hgh).hom.app K) =
      (factorIso ek hfg hh hk).hom.app K ≫
        (factorIso efg hf hg hfg).hom.app ((shriek h hh).obj K)
  /-- The unit `(𝟙_X)^! ≅ 𝟭`. -/
  unitIso (X : Scheme.{u}) (h : IsShriekable (𝟙 X)) : shriek (𝟙 X) h ≅ 𝟭 (𝒟 X)
  /-- The left unit law: the comparison for `g = g ∘ 𝟙_X`, followed by the unit at `g^! K`, is the
  identity of `g^! K`. -/
  factorIso_id_comp {X Y : Scheme.{u}} {g : X ⟶ Y} (h : IsShriekable (𝟙 X)) (hg : IsShriekable g)
    (K : 𝒟 Y) :
    (factorIso (Category.id_comp g) h hg hg).hom.app K ≫
      (unitIso X h).hom.app ((shriek g hg).obj K) = 𝟙 _
  /-- The right unit law: the comparison for `f = 𝟙_Y ∘ f`, followed by `f^!` of the unit at `K`,
  is the identity of `f^! K`. -/
  factorIso_comp_id {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : IsShriekable f) (h : IsShriekable (𝟙 Y))
    (K : 𝒟 Y) :
    (factorIso (Category.comp_id f) hf h hf).hom.app K ≫
      (shriek f hf).map ((unitIso Y h).hom.app K) = 𝟙 _

/-- A finite covering of `X` by opens which are separated and of finite type over the base
`p : X ⟶ S`. This is the `𝒰 : X = ⋃ U_i` of [Stacks, Tag 0AU5]; the source takes the `U_i`
affine, which is a way of guaranteeing the separatedness recorded here. -/
structure SeparatedCovering {X S : Scheme.{u}} (p : X ⟶ S) (ι : Type w) where
  /-- The members of the covering. -/
  U : ι → X.Opens
  /-- The covering is finite, as in the source. -/
  finite : Finite ι
  /-- The members cover `X`. -/
  covers : ⨆ i, U i = ⊤
  /-- Each member is separated and of finite type over the base. -/
  shriekable : ∀ i, IsShriekable ((U i).ι ≫ p)

namespace UpperShriek

variable {𝒟} (A : UpperShriek 𝒟) {X S : Scheme.{u}} {p : X ⟶ S}
  (hp : IsFiniteTypeOverNoetherian p)

/-- The restriction `K|_U` of a complex to an open subscheme, as `(U → X)^! K` ([Stacks, Tag 0AU0]).
-/
abbrev restrictTo (U : X.Opens) (K : 𝒟 X) : 𝒟 U.toScheme :=
  (A.shriek U.ι (hp.isShriekable_ι U)).obj K

/-- The local model `(U → S)^! ω_S^•` on an open subscheme `U` separated over the base ([Stacks, Tag
0AU5]). -/
abbrev localModel {U : X.Opens} (hU : IsShriekable (U.ι ≫ p)) (ωS : 𝒟 S) : 𝒟 U.toScheme :=
  (A.shriek (U.ι ≫ p) hU).obj ωS

/-- The restriction to `W ≤ U` of an isomorphism `K|_U ≅ (U → S)^! ω_S^•`, as an isomorphism `K|_W ≅
(W → S)^! ω_S^•`. -/
def restrictLocalIso (ωS : 𝒟 S) (K : 𝒟 X) {W U : X.Opens} (h : W ≤ U)
    (hU : IsShriekable (U.ι ≫ p))
    (α : A.restrictTo hp U K ≅ A.localModel hU ωS) :
    A.restrictTo hp W K ≅ A.localModel (hp.isShriekable_le h hU) ωS :=
  (A.factorIso (X.homOfLE_ι h) (hp.isShriekable_homOfLE h) (hp.isShriekable_ι U)
      (hp.isShriekable_ι W)).app K ≪≫
    (A.shriek (X.homOfLE h) (hp.isShriekable_homOfLE h)).mapIso α ≪≫
    ((A.factorIso (show X.homOfLE h ≫ U.ι ≫ p = W.ι ≫ p by
        rw [← Category.assoc, X.homOfLE_ι]) (hp.isShriekable_homOfLE h) hU
        (hp.isShriekable_le h hU)).app ωS).symm

end UpperShriek

/-- A dualizing complex on `X` normalized relative to `ω_S^•` and the covering `𝒰`: the pair
`(K, α_i)` of [Stacks, Tag 0AU5], consisting of a complex on `X` and isomorphisms
`α_i : K|_{U_i} ≅ ω_{U_i}^•` whose transition isomorphisms on overlaps are the canonical
ones.

The source states the compatibility as `φ_{ij} = α_j|_{U_i ∩ U_j} ∘ α_i^{-1}|_{U_i ∩ U_j}`
for the canonical `φ_{ij} : ω_i^•|_{U_i ∩ U_j} → ω_j^•|_{U_i ∩ U_j}`. Since `φ_{ij}` is by
construction the composite of the two canonical comparisons `ω_i^•|_{U_i ∩ U_j} ≅
ω_{U_i ∩ U_j}^•` and `ω_{U_i ∩ U_j}^• ≅ ω_j^•|_{U_i ∩ U_j}`, that condition says exactly that
`α_i` and `α_j` restrict to the *same* isomorphism `K|_{U_i ∩ U_j} ≅ ω_{U_i ∩ U_j}^•`, which
is the form used here. -/
structure Normalized {𝒟 : Scheme.{u} → Type v} [∀ X : Scheme.{u}, Category.{v'} (𝒟 X)]
    (A : UpperShriek 𝒟) {X S : Scheme.{u}} {p : X ⟶ S}
    (hp : IsFiniteTypeOverNoetherian p) (ωS : 𝒟 S) {ι : Type w}
    (𝒰 : SeparatedCovering p ι) where
  /-- The complex `ω_X^•` itself. -/
  complex : 𝒟 X
  /-- The normalization isomorphism `α_i : K|_{U_i} ≅ ω_{U_i}^•` on each member. -/
  localIso (i : ι) : A.restrictTo hp (𝒰.U i) complex ≅ A.localModel (𝒰.shriekable i) ωS
  /-- On an overlap, `α_i` and `α_j` restrict to the same isomorphism. -/
  compat (i j : ι) :
    A.restrictLocalIso hp ωS complex (inf_le_left : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U i)
        (𝒰.shriekable i) (localIso i) =
      A.restrictLocalIso hp ωS complex (inf_le_right : 𝒰.U i ⊓ 𝒰.U j ≤ 𝒰.U j)
        (𝒰.shriekable j) (localIso j)

end DCAG.Duality
