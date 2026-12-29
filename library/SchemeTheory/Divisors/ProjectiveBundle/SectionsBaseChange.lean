/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Descent.FlatBaseChange

/-!
# Base change of the bijection between sections of a projective bundle and invertible quotients

Let `g : X ⟶ Y` be an arbitrary morphism of schemes and `E` a quasi-coherent `𝒪_Y`-module. Write
`π : 𝐏(E) ⟶ Y` and `π' : 𝐏(g^*E) ⟶ X` for the two projections and
`b : 𝐏(g^*E) ⟶ 𝐏(E)` for the base-change comparison morphism
`DCAG.RelativeProj.projectiveBundleBaseChange`, whose square with `π`, `π'` and `g` is
cartesian (`DCAG.RelativeProj.isPullback_projectiveBundleToBase_baseChange`).

Tag 0B3V's last sentence asserts that its bijection between the sections of `π` and the
invertible quotients of `E` is compatible with base change. This file proves the half of that
sentence concerning the bijection, in the form of a commuting square: the forward map of the
bijection, `DCAG.RelativeProj.TautologicalDatum.sectionsMap`, carries the base change of a
section to the base change of the invertible quotient it classifies.

The left-hand vertical map is `DCAG.RelativeProj.sectionBaseChange`, the section of `π'`
obtained from a section of `π` by the universal property of the cartesian square — so it is
canonical and not a hypothesis. The right-hand vertical map is
`DCAG.ProjectiveBundleQuotients.baseChangeClass`, the pullback of invertible quotients on
isomorphism classes. The tautological datum on `𝐏(g^*E)` is the base-changed one,
`DCAG.RelativeProj.TautologicalDatum.baseChange`.

## Main results

* `DCAG.Modules.pullbackComp_congr_assoc`: the associativity coherence of the pullback
  pseudofunctor on sheaves of modules, with the three composites carried as free variables so
  that it applies at a composite named in another way. This is the component form of
  `AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity`.
* `DCAG.Modules.sectionSquare_coherence` and
  `DCAG.Modules.sectionSquare_coherence_inv`: **the two identifications of `g^*M` with
  `σ'^*b^*π^*M` agree**, for a section `σ` of `π`, a section `σ'` of `π'` lying over it, and a
  square `b ≫ π = π' ≫ g`. One goes through the section `σ'` and the comparison of
  `b^*π^*` with `π'^*g^*`; the other through the section `σ` and the comparison of `σ'^*b^*`
  with `g^*σ^*`. Stated for arbitrary schemes and morphisms, with no projective bundle in
  sight; it is exactly the pasting coherence of the pullback pseudofunctor at the two squares.

## Implementation notes

**No `hE : E' ≅ g^*E` binder, and no hypothesis on `g` or on the rank of `E`.** The module on
the new base is literally `g^*E` and the comparison is the identity, which is the shape Tag 0B3V
states its base-change clause in. `DCAG.RelativeProj.projectiveBundleBaseChange` and
`DCAG.RelativeProj.TautologicalDatum.baseChange` both take the comparison as an argument, and
every use below passes `Iso.refl _`.

**The statement is about `sectionsMap`, not about
`DCAG.RelativeProj.TautologicalDatum.sectionsEquivInvertibleQuotients`.** `sectionsMap` is the
forward map of Tag 0B3V's bijection and is unconditional, whereas the bijection itself is only
available under `DCAG.RelativeProj.TautologicalDatum.IsUniversal`. Stating the square for
`sectionsMap` is therefore strictly stronger: it is the compatibility of the bijection with base
change wherever the bijection exists, and it assumes nothing about whether it does. In
particular nothing here is conditional on the bijectivity half of the tag.

**The tautological datum on `𝐏(E)` is a hypothesis.** The clause's own content is the commuting
square; which datum sits on `𝐏(E)` is not part of it, and the square is proved for every datum.

**The one declaration that is not formal bookkeeping is `sectionSquare_coherence`.** Everything
else is transport. Its proof is three instances of `pullbackComp_congr_assoc` — at the triples
`(g, σ, π)`, `(σ', b, π)` and `(σ', π', g)` — together with the two unitality coherences
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality` and `_right_unitality` of the
pullback pseudofunctor. The three composites that those three instances share are `g ≫ σ`,
`π' ≫ g` and `g` itself, and it is the two ways of reading `σ' ≫ b ≫ π` — as `(g ≫ σ) ≫ π`
and as `(σ' ≫ π') ≫ g`, both equal to `g` — that make the two routes agree.

**Why `Category.assoc` and `Functor.map_comp` are crossed in term mode.** The source of
`(Scheme.Modules.pullbackId X).inv.app M` is `(𝟭 X.Modules).obj M` rather than `M`, and
`(DCAG.RelativeProj.TautologicalDatum.baseChange g E E' hE D).twist` is
`(Scheme.Modules.pullback b).obj D.twist` only after unfolding the structure instance. Neither
is a syntactic match, so `rw` and `simp only` fail to find their patterns on the composites
below, while unification at default transparency succeeds. `Eq.trans`,
`CategoryTheory.whisker_eq` and the explicit `(Scheme.Modules.pullback g).map_comp` are used at
those three places; `ProjectiveBundle/TautologicalBaseChange.lean` records the same wall and the
same remedy.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.Modules

variable {A B C D : Scheme.{u}}

/-- **Associativity of the pullback comparison of sheaves of modules**, in the form that carries
the three composites `f ≫ h`, `h ≫ k` and `(f ≫ h) ≫ k` as free variables together with their
identifications, so that it applies at a composite a consumer names in another way. Substituting
the three identifications reduces it to
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity`. -/
theorem pullbackComp_congr_assoc (f : A ⟶ B) (h : B ⟶ C) (k : C ⟶ D)
    (c : A ⟶ C) (hc : f ≫ h = c) (d : B ⟶ D) (hd : h ≫ k = d) (e : A ⟶ D)
    (he : c ≫ k = e) (M : D.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp h k).hom.app M ≫
          (Scheme.Modules.pullbackCongr hd).hom.app M) ≫
        (Scheme.Modules.pullbackComp f d).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          (show f ≫ d = e by rw [← hd, ← hc, Category.assoc] at *; exact he)).hom.app M =
      ((Scheme.Modules.pullbackComp f h).hom.app ((Scheme.Modules.pullback k).obj M) ≫
          (Scheme.Modules.pullbackCongr hc).hom.app ((Scheme.Modules.pullback k).obj M)) ≫
        ((Scheme.Modules.pullbackComp c k).hom.app M ≫
          (Scheme.Modules.pullbackCongr he).hom.app M) := by
  subst hc hd he
  have key := NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity (f := f) (g := h) (h := k)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at key
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl]
  rw [← key]
  simp

section Coherence

variable {X Y P P' : Scheme.{u}} (g : X ⟶ Y) (σ : Y ⟶ P) (π : P ⟶ Y) (σ' : X ⟶ P')
  (π' : P' ⟶ X) (b : P' ⟶ P)

/-- **The two routes from `g^*σ^*π^*M` to `g^*M` agree.** For a section `σ` of `π`, a section
`σ'` of `π'` with `σ' ≫ b = g ≫ σ`, and a square `b ≫ π = π' ≫ g`, one route uses the square
comparison of `σ'^*b^*` with `g^*σ^*`, the comparison of `b^*π^*` with `π'^*g^*` and the section
`σ'`; the other uses the section `σ` directly. No scheme here is a projective bundle: this is the
pasting coherence of the pullback pseudofunctor at the two squares. -/
theorem sectionSquare_coherence (hσ : σ ≫ π = 𝟙 Y) (hσ' : σ' ≫ π' = 𝟙 X)
    (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp g σ).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp σ' b).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' π').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  have he : (g ≫ σ) ≫ π = g := by rw [Category.assoc, hσ, Category.comp_id]
  have h1 := pullbackComp_congr_assoc g σ π (g ≫ σ) rfl (𝟙 Y) hσ g he M
  have h2 := pullbackComp_congr_assoc σ' b π (g ≫ σ) hbc (π' ≫ g) hb g he M
  have h3 := pullbackComp_congr_assoc σ' π' g (𝟙 X) hσ' (π' ≫ g) rfl g (Category.id_comp g) M
  have u1 := NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_left_unitality (f := g)) M
  have u2 := NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_right_unitality (f := g)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, eqToHom_app] at u1 u2
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    Functor.map_comp, Category.assoc] at h1 h2 h3 ⊢
  have u1' : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pullbackComp g (𝟙 Y)).hom.app M ≫ eqToHom (by simp) := by
    rw [← u1]
    simp
  have u2' : (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app M ≫ eqToHom (by simp) := by
    rw [← u2]
    simp
  rw [u1', u2', h1, ← h3]
  simp only [NatTrans.id_app]
  have cancel : ∀ {W : X.Modules}
      (t : (Scheme.Modules.pullback σ').obj ((Scheme.Modules.pullback (π' ≫ g)).obj M) ⟶ W),
      (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).inv.app M) ≫
          (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
          (Scheme.Modules.pullback σ').map
            (𝟙 ((Scheme.Modules.pullback (π' ≫ g)).obj M)) ≫ t = t := by
    intro W t
    rw [(Scheme.Modules.pullback σ').map_id, Category.id_comp, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, (Scheme.Modules.pullback σ').map_id, Category.id_comp]
  rw [cancel, h2]
  simp

/-- **The same coherence read in the other direction**, from `g^*M` to `g^*σ^*π^*M`, which is the
direction in which a quotient map pulled back along a section is written. Both composites are
isomorphisms, so this is `DCAG.Modules.sectionSquare_coherence` with every factor inverted. -/
theorem sectionSquare_coherence_inv (hσ : σ ≫ π = 𝟙 Y) (hσ' : σ' ≫ π' = 𝟙 X)
    (hb : b ≫ π = π' ≫ g) (hbc : σ' ≫ b = g ≫ σ) (M : Y.Modules) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp σ' π').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).inv.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' b).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp g σ).inv.app ((Scheme.Modules.pullback π).obj M) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).inv.app M) := by
  have tele : ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).hom.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).hom.app M)) ≫
      ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp σ π).inv.app M)) = 𝟙 _ := by
    simp only [Category.assoc, ← Functor.map_comp]
    simp
  have tele' : ((Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp σ' π').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).inv.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' b).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp g σ).inv.app ((Scheme.Modules.pullback π).obj M)) ≫
      ((Scheme.Modules.pullbackComp g σ).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hbc).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp σ' b).inv.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp b π).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackCongr hb).hom.app M) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp π' g).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ' π').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ').hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M)) = 𝟙 _ := by
    simp
  rw [sectionSquare_coherence g σ π σ' π' b hσ hσ' hb hbc M] at tele'
  have gen : ∀ {A B : X.Modules} (p q : A ⟶ B) (k : B ⟶ A),
      p ≫ k = 𝟙 A → k ≫ q = 𝟙 B → p = q := by
    intro A B p q k h1 h2
    rw [← Category.comp_id p, ← h2, ← Category.assoc, h1, Category.id_comp]
  exact gen _ _ _ tele' tele

end Coherence

end DCAG.Modules

end
