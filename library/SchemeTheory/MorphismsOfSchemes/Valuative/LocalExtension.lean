/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Valuative/LocalExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective

/-!
# Extension of a local homomorphism to a morphism

Let `X` and `Y` be schemes over `S`, `x` and `y` points over the same point of `S`, and `𝒪_{Y,y} →
𝒪_{X,x}` a local homomorphism over the local ring of `S`. If `Y` is locally of finite type over `S`,
and `X` has injective germs at `x` or is reduced with finitely many irreducible components, the
homomorphism is given by a morphism over `S` from an open neighbourhood of `x` to `Y`.

## Main results

* `AlgebraicGeometry.exists_open_morphism_inducing_localHom_of_isGermInjectiveAt`: the case of
  injective germs.
* `AlgebraicGeometry.exists_open_morphism_inducing_localHom_of_isReduced`: the reduced case.

## References

* [Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For equal points, the specialization map of the stalks is the canonical isomorphism. -/
lemma stalkSpecializes_of_eq_eqToHom {Z : Scheme.{u}} {a b : Z} (e : a = b) :
    Z.presheaf.stalkSpecializes (Inseparable.of_eq e).specializes =
      eqToHom (congrArg (fun z ↦ Z.presheaf.stalk z) e).symm := by
  cases e
  simp

/-- For equal points, `TopCat.Presheaf.stalkCongr` is the canonical isomorphism. -/
lemma stalkCongr_of_eq_eqToHom {Z : Scheme.{u}} {a b : Z} (e : a = b) :
    (Z.presheaf.stalkCongr (.of_eq e)).hom =
      eqToHom (congrArg (fun z ↦ Z.presheaf.stalk z) e) := by
  cases e
  simp [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]

/-- The canonical isomorphisms of the stalks at three equal points are compatible with
`TopCat.Presheaf.stalkCongr`. -/
lemma stalkCongr_transport {Z : Scheme.{u}} {a b c : Z}
    (e : a = b) (p : a = c) (q : b = c) :
    eqToHom (congrArg (fun z ↦ Z.presheaf.stalk z) p).symm ≫
      (Z.presheaf.stalkCongr (.of_eq e)).hom =
        eqToHom (congrArg (fun z ↦ Z.presheaf.stalk z) q).symm := by
  cases e
  have hpq : p = q := Subsingleton.elim _ _
  rw [hpq, stalkCongr_of_eq_eqToHom]
  all_goals simp

/-- Equal morphisms from the spectrum of a local ring give, up to the canonical isomorphism, the
same map on the stalk at the image of the closed point. -/
lemma stalkClosedPointTo_congr {Z : Scheme.{u}} {R : CommRingCat.{u}}
    [IsLocalRing R] {f g : Spec R ⟶ Z} (e : f = g) :
    Scheme.stalkClosedPointTo f =
      eqToHom (congrArg (fun z ↦ Z.presheaf.stalk z)
        (congrArg (fun h : Spec R ⟶ Z => h (IsLocalRing.closedPoint R)) e)) ≫
        Scheme.stalkClosedPointTo g := by
  cases e
  simp

/-- If a morphism `g` from the spectrum of a local ring `R` is given by a local homomorphism
`φ : 𝒪_{Y,y} ⟶ R`, it sends the closed point to `y`, and `φ` is its map on the stalk there. -/
private lemma stalkClosedPointTo_of_specMap_comp_fromSpecStalk
    {Y : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R] {y : Y}
    (φ : Y.presheaf.stalk y ⟶ R) (hφ : IsLocalHom φ.hom) {g : Spec R ⟶ Y}
    (hg : Spec.map φ ≫ Y.fromSpecStalk y = g) :
    ∃ h : g (IsLocalRing.closedPoint R) = y,
      eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) h).symm ≫ Scheme.stalkClosedPointTo g = φ := by
  let e := AlgebraicGeometry.SpecToEquivOfLocalRing Y (CommRingCat.of R)
  have he : e g = ⟨y, ⟨φ, hφ⟩⟩ := by
    rw [← hg]
    exact e.apply_symm_apply ⟨y, ⟨φ, hφ⟩⟩
  obtain ⟨h, hmap⟩ := (AlgebraicGeometry.SpecToEquivOfLocalRing_eq_iff).mp he
  rw [AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst] at h
  rw [AlgebraicGeometry.SpecToEquivOfLocalRing_apply_snd_coe] at hmap
  have hmap' : Scheme.stalkClosedPointTo g =
      eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) h) ≫ φ :=
    hmap.trans (congrArg (· ≫ φ) (stalkCongr_of_eq_eqToHom h))
  exact ⟨h, by rw [hmap']; simp⟩

/-- The morphism from the spectrum of `𝒪_{X,x}` to an open neighbourhood `U` of `x` sends the closed
point to `x`. -/
private lemma fromSpecStalkOfMem_closedPoint {X : Scheme.{u}} (U : X.Opens) {x : X} (hxU : x ∈ U) :
    U.fromSpecStalkOfMem x hxU (IsLocalRing.closedPoint (X.presheaf.stalk x)) = ⟨x, hxU⟩ := by
  let z : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint _
  apply Subtype.ext
  change U.ι ((U.fromSpecStalkOfMem x hxU) z) = x
  rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]

/-- The map on the stalk at `x` of the morphism from the spectrum of `𝒪_{X,x}` to an open
neighbourhood `U` of `x` is the canonical isomorphism of `𝒪_{U,x}` with `𝒪_{X,x}`. -/
private lemma stalkClosedPointTo_fromSpecStalkOfMem {X : Scheme.{u}} (U : X.Opens) {x : X}
    (hxU : x ∈ U) :
    Scheme.stalkClosedPointTo (U.fromSpecStalkOfMem x hxU) =
      (U.toScheme.presheaf.stalkCongr (.of_eq (fromSpecStalkOfMem_closedPoint U hxU))).hom ≫
        (U.stalkIso ⟨x, hxU⟩).hom := by
  let z : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint _
  have hclosed : (X.fromSpecStalk x) z = x := Scheme.fromSpecStalk_closedPoint
  have hUclosed := fromSpecStalkOfMem_closedPoint U hxU
  let q : U.toScheme := (U.fromSpecStalkOfMem x hxU) z
  have hbase : U.ι q = x := congrArg Subtype.val hUclosed
  have hsourceComp :
      U.ι.stalkMap q ≫ Scheme.stalkClosedPointTo (U.fromSpecStalkOfMem x hxU) =
        (X.presheaf.stalkCongr (.of_eq hbase)).hom := by
    have hfrom : U.fromSpecStalkOfMem x hxU ≫ U.ι = X.fromSpecStalk x :=
      Scheme.Opens.fromSpecStalkOfMem_ι U x hxU
    have hsc : Scheme.stalkClosedPointTo (X.fromSpecStalk x) =
        (X.presheaf.stalkCongr (.of_eq hclosed)).hom :=
      Scheme.stalkClosedPointTo_fromSpecStalk x
    rw [← Scheme.stalkClosedPointTo_comp, stalkClosedPointTo_congr hfrom, hsc,
      stalkCongr_of_eq_eqToHom hclosed, stalkCongr_of_eq_eqToHom hbase]
    exact eqToHom_trans _ _
  let qx : U := ⟨x, hxU⟩
  have hsourceCongr := Scheme.Hom.stalkMap_congr_point U.ι q qx hUclosed
  have hsourceOther :
      U.ι.stalkMap q ≫ (U.toScheme.presheaf.stalkCongr (.of_eq hUclosed)).hom ≫
          (U.stalkIso qx).hom = (X.presheaf.stalkCongr (.of_eq hbase)).hom := by
    calc
      _ = (X.presheaf.stalkCongr (.of_eq hbase)).hom ≫ U.ι.stalkMap qx ≫
          (U.stalkIso qx).hom :=
        congrArg (fun k ↦ k ≫ (U.stalkIso qx).hom) hsourceCongr
      _ = (X.presheaf.stalkCongr (.of_eq hbase)).hom := by
        rw [← U.stalkIso_inv qx]
        simp
  apply (cancel_epi (U.ι.stalkMap q)).mp
  rw [hsourceComp, hsourceOther]

/-- Let `f` be a morphism to `Y` from an open neighbourhood `U` of `x` that agrees on the spectrum
of `𝒪_{X,x}` with the morphism given by a local homomorphism `φ : 𝒪_{Y,y} ⟶ 𝒪_{X,x}`. Then `f` sends
`x` to `y`, and its stalk map at `x` is `φ`. -/
lemma stalkMap_eq_of_specMap_comp_fromSpecStalk_eq
    {X Y : Scheme.{u}} {x : X} {y : Y} (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
    (hφlocal : IsLocalHom φ.hom)
    {U : X.Opens} (hxU : x ∈ U) (f : U.toScheme ⟶ Y)
    (hspec : Spec.map φ ≫ Y.fromSpecStalk y = U.fromSpecStalkOfMem x hxU ≫ f) :
    ∃ hfy : f ⟨x, hxU⟩ = y,
      ((U.stalkIso ⟨x, hxU⟩).hom.hom.comp
        ((f.stalkMap ⟨x, hxU⟩).hom.comp
          (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hfy).symm).hom)) = φ.hom := by
  let qx : U := ⟨x, hxU⟩
  let q : U.toScheme := (U.fromSpecStalkOfMem x hxU) (IsLocalRing.closedPoint _)
  have hq : q = qx := fromSpecStalkOfMem_closedPoint U hxU
  obtain ⟨hpoint, hφ⟩ := stalkClosedPointTo_of_specMap_comp_fromSpecStalk φ hφlocal hspec
  have hfy : f qx = y := (congrArg f hq).symm.trans hpoint
  refine ⟨hfy, ?_⟩
  have hcomp : Scheme.stalkClosedPointTo (U.fromSpecStalkOfMem x hxU ≫ f) =
      f.stalkMap q ≫ Scheme.stalkClosedPointTo (U.fromSpecStalkOfMem x hxU) := by
    simpa using Scheme.stalkClosedPointTo_comp (U.fromSpecStalkOfMem x hxU) f
  have hfac :
      eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hfy).symm ≫
          f.stalkMap qx ≫ (U.stalkIso qx).hom = φ := by
    rw [← hφ, hcomp, stalkClosedPointTo_fromSpecStalkOfMem,
      ← stalkCongr_transport (congrArg f hq) hpoint hfy, Category.assoc]
    exact (congrArg (fun k ↦ eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hpoint).symm ≫ k ≫
      (U.stalkIso qx).hom) (Scheme.Hom.stalkMap_congr_point f q qx hq)).symm
  simpa only [CommRingCat.hom_comp, RingHom.comp_assoc, qx] using
    congrArg CommRingCat.Hom.hom hfac

/-- Compatibility of a homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` with the maps from the local ring of the
base, as an equality of morphisms. -/
lemma stalkMap_comp_eq_stalkSpecializes_comp_stalkMap
    {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    {s : S} (x : X) (y : Y) (hx : pX x = s) (hy : pY y = s)
    (phi : Y.presheaf.stalk y →+* X.presheaf.stalk x)
    (hphiS : phi.comp
        ((pY.stalkMap y).hom.comp
          (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm).hom) =
      (pX.stalkMap x).hom.comp
        (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm).hom) :
    pY.stalkMap y ≫ CommRingCat.ofHom phi =
      S.presheaf.stalkSpecializes (Inseparable.of_eq (hx.trans hy.symm)).specializes ≫
        pX.stalkMap x := by
  have e : pX x = pY y := hx.trans hy.symm
  let φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom phi
  have htransport :
      eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm ≫
        S.presheaf.stalkSpecializes (Inseparable.of_eq e).specializes =
      eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm := by
    rw [stalkSpecializes_of_eq_eqToHom e, eqToHom_trans]
  refine (cancel_epi (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm)).mp ?_
  change _ ≫ pY.stalkMap y ≫ φ = _
  calc
    _ = (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm ≫
        pY.stalkMap y) ≫ φ := by rw [Category.assoc]
    _ = eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm ≫ pX.stalkMap x :=
      CommRingCat.hom_ext hphiS
    _ = _ := by rw [← htransport, Category.assoc]

/-- Let `Y` be locally of finite type over `S` and let the germs of `X` at `x` be injective. A local
homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` over the local ring of `S` is given by a morphism over `S` from an
open neighbourhood of `x` to `Y`. -/
lemma exists_open_morphism_inducing_localHom_of_isGermInjectiveAt
    {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    (s : S) (x : X) (y : Y) (hx : pX x = s) (hy : pY y = s)
    (phi : Y.presheaf.stalk y →+* X.presheaf.stalk x)
    (hphi : IsLocalHom phi)
    (hphiS : phi.comp
        ((pY.stalkMap y).hom.comp
          (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm).hom) =
      (pX.stalkMap x).hom.comp
        (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm).hom)
    (hft : LocallyOfFiniteType pY) (hgerm : X.IsGermInjectiveAt x) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (f : (U : Scheme.{u}) ⟶ Y)
      (_hf : f ≫ pY = U.ι ≫ pX)
      (hfy : f ⟨x, hxU⟩ = y),
      ((U.stalkIso ⟨x, hxU⟩).hom.hom.comp
          ((f.stalkMap ⟨x, hxU⟩).hom.comp
            (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hfy).symm).hom)) = phi := by
  let φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x := CommRingCat.ofHom phi
  have : IsLocalHom φ.hom := hphi
  obtain ⟨U, hxU, f, hspec, hf⟩ := spread_out_of_isGermInjective pX pY (hx.trans hy.symm) φ
    (stalkMap_comp_eq_stalkSpecializes_comp_stalkMap pX pY x y hx hy phi hphiS)
  exact ⟨U, hxU, f, hf, stalkMap_eq_of_specMap_comp_fromSpecStalk_eq φ hphi hxU f hspec⟩

/-- **Stacks 0BX6.** Let `Y` be locally of finite type over `S` and `X` reduced with finitely many
irreducible components. A local homomorphism `𝒪_{Y,y} → 𝒪_{X,x}` over the local ring of `S` is given
by a morphism over `S` from an open neighbourhood of `x` to `Y`. -/
@[stacks 0BX6 "local_extension", ega "I 6.5.1" "(ii), X reduced case"]
lemma exists_open_morphism_inducing_localHom_of_isReduced
    {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    (s : S) (x : X) (y : Y) (hx : pX x = s) (hy : pY y = s)
    (phi : Y.presheaf.stalk y →+* X.presheaf.stalk x)
    (hphi : IsLocalHom phi)
    (hphiS : phi.comp
        ((pY.stalkMap y).hom.comp
          (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hy).symm).hom) =
      (pX.stalkMap x).hom.comp
        (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hx).symm).hom)
    (hft : LocallyOfFiniteType pY) (hred : IsReduced X)
    (hcomp : (irreducibleComponents X).Finite) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (f : (U : Scheme.{u}) ⟶ Y)
      (_hf : f ≫ pY = U.ι ≫ pX)
      (hfy : f ⟨x, hxU⟩ = y),
      ((U.stalkIso ⟨x, hxU⟩).hom.hom.comp
          ((f.stalkMap ⟨x, hxU⟩).hom.comp
            (eqToHom (congrArg (fun z ↦ Y.presheaf.stalk z) hfy).symm).hom)) = phi := by
  have := X.isGermInjective_of_isReduced_of_finite_irreducibleComponents hcomp
  exact exists_open_morphism_inducing_localHom_of_isGermInjectiveAt pX pY s x y hx hy phi
    hphi hphiS hft inferInstance

end AlgebraicGeometry

end
