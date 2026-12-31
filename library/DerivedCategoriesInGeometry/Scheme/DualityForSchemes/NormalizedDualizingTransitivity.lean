/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NormalizedDualizingTransitivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeCategory
public import Preliminaries.Tags.StacksAttribute

/-!
# Transitivity of normalization of dualizing complexes

Let `S` be a Noetherian scheme carrying a complex `ω_S^•`, let `Y` be of finite type over `S`
and let `X` be of finite type over `Y`. A dualizing complex on `X` normalized relative to
`ω_S^•` is then normalized relative to a dualizing complex on `Y` normalized relative to
`ω_S^•`. This file states and proves that transitivity.

The statement is about the upper shriek functors `f^!` of [Stacks, Tag 0A9Y], which this
repository does not yet carry: they are built from the right adjoint of `Rf_*`
([Stacks, Tag 0A9E]) and Nagata compactification, and their composition comparison
([Stacks, Tag 0ATX]) and coherence ([Stacks, Tag 0ATY]) are what the bookkeeping below runs
on. The formalism is therefore a *parameter* here, `DCAG.Duality.UpperShriek`, bundling
exactly those three things, and the normalization relation is **defined** from it rather than
assumed, so that the transitivity statement has content.

## Main definitions

* `DCAG.Duality.IsShriekable` — the morphisms for which `f^!` is defined: separated, of
  finite type, with Noetherian target.
* `DCAG.Duality.IsFiniteTypeOverNoetherian` — the standing hypothesis on the schemes of
  [Stacks, Tag 0AU5]: of finite type over a Noetherian base.
* `DCAG.Duality.UpperShriek` — an upper shriek formalism: a functor `f^!` for every
  shriekable `f`, a composition comparison, and its associativity coherence.
* `DCAG.Duality.UpperShriek.factorIso` — the comparison `k^! ≅ f^! ∘ g^!` attached to a
  factorization `k = g ∘ f`, the only way the comparison is used below.
* `DCAG.Duality.SeparatedCovering` — a finite covering of `X` by opens separated and of
  finite type over the base, the `𝒰` of [Stacks, Tag 0AU5].
* `DCAG.Duality.Normalized` — a complex normalized relative to `ω_S^•` and `𝒰`: the pair
  `(K, α_i)` of [Stacks, Tag 0AU5] together with its compatibility on overlaps.

## References

* [Stacks Project, Tag 0AU5](https://stacks.math.columbia.edu/tag/0AU5)
* [Stacks Project, Tag 0AUB](https://stacks.math.columbia.edu/tag/0AUB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v v' w w'

namespace DCAG.Duality

/-- A morphism admits an upper shriek functor when it is separated, of finite type, and has
Noetherian target. These are the morphisms of the categories `FTS_S` of
[Stacks, Tag 0F42] for which [Stacks, Tag 0A9Y] constructs `f^!`. -/
structure IsShriekable {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- The target is Noetherian, so that `f` admits a compactification. -/
  target_noetherian : AlgebraicGeometry.IsNoetherian Y
  /-- The morphism is separated and of finite type. -/
  separatedFiniteType : isSeparatedFiniteType f

/-- A scheme of finite type over a Noetherian base. This is the standing hypothesis on the
schemes `X` of [Stacks, Tag 0AU5]: unlike the objects of `FTS_S`, they are *not* assumed
separated over the base. -/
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

/-- An open subscheme of an open subscheme separated over the base is itself separated over
the base, so inherits shriekability of its structure morphism. -/
theorem isShriekable_le (hp : IsFiniteTypeOverNoetherian p) {W U : X.Opens} (h : W ≤ U)
    (hU : IsShriekable (U.ι ≫ p)) : IsShriekable (W.ι ≫ p) :=
  IsShriekable.of_eq (by rw [← Category.assoc, X.homOfLE_ι])
    ((hp.isShriekable_homOfLE h).comp hU)

end IsFiniteTypeOverNoetherian

variable (𝒟 : Scheme.{u} → Type v) [∀ X : Scheme.{u}, Category.{v'} (𝒟 X)]

/-- An *upper shriek formalism* on a family of categories `𝒟` indexed by schemes: a functor
`f^! : 𝒟 Y ⥤ 𝒟 X` for every separated finite-type `f : X ⟶ Y` with Noetherian target, the
canonical comparison `k^! ≅ f^! ∘ g^!` for every factorization `k = g ∘ f`, and the
associativity coherence making these into a pseudofunctor.

The three fields are [Stacks, Tag 0A9Y] (the construction of `f^!` on `D_QCoh^+`, through
[Stacks, Tag 0A9E] and [Stacks, Tag 0AA0]), [Stacks, Tag 0ATX] and [Stacks, Tag 0ATY].

The comparison is taken in the *factored* form `k^! ≅ f^! ∘ g^!` for `e : f ≫ g = k` rather
than as `(g ∘ f)^! ≅ f^! ∘ g^!`. The two carry the same data, since `e` forces `k = f ≫ g`,
but the factored form lets the associativity coherence be stated without transporting along
`Category.assoc`: both bracketings of a triple composite are compared with one and the same
morphism `k`. -/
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

/-- The restriction `K|_U` of a complex to an open subscheme, read as `(U → X)^! K`; by
[Stacks, Tag 0AU0] this agrees with derived restriction. -/
abbrev restrictTo (U : X.Opens) (K : 𝒟 X) : 𝒟 U.toScheme :=
  (A.shriek U.ι (hp.isShriekable_ι U)).obj K

/-- The local model `ω_U^• = (U → S)^! ω_S^•` of [Stacks, Tag 0AU5] attached to an open
subscheme separated over the base. -/
abbrev localModel {U : X.Opens} (hU : IsShriekable (U.ι ≫ p)) (ωS : 𝒟 S) : 𝒟 U.toScheme :=
  (A.shriek (U.ι ≫ p) hU).obj ωS

/-- The restriction to `W ≤ U` of a normalization isomorphism `α_U : K|_U ≅ ω_U^•`, read as
an isomorphism `K|_W ≅ ω_W^•` through the canonical comparisons on both sides. -/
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

/-! ### Transitivity

The bookkeeping of [Stacks, Tag 0AUB]. -/

end DCAG.Duality

end
