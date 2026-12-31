/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/IntersectionEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.MoreOnGroupoidSchemes.FunctionsOnIntersection
public import SchemeTheory.MoreOnGroupoidSchemes.InverseImageStalk
import Mathlib.AlgebraicGeometry.PullbackCarrier
import SchemeTheory.PropertiesOfSchemes.QuasiAffine
import SchemeTheory.Schemes.OpensTopIsoNaturality

/-!
# Intersections of quasi-compact opens of ind-quasi-affine schemes

## Main definitions

* `AlgebraicGeometry.subsetLocallyRingedSpace`: the locally ringed space `(E, 𝒪_X|_E)` on a subset
  `E`.

## Main results

* `AlgebraicGeometry.exists_iInter_iso_iInter_in_specΓ`: an intersection `E` of quasi-compact opens
  of an ind-quasi-affine scheme is an intersection of quasi-compact opens of `Spec Γ(E, 𝒪_X)`.
* `AlgebraicGeometry.isOpen_image_toΓSpec_of_isOpen`: opens of `X` in `E` are open in `Spec Γ(E,
  𝒪_X)`.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry

/-- Let `ψ i : A i ⟶ R` be homomorphisms such that any two elements of `R` are in the image of one
of them. A homomorphism from `R` is the localization at a prime `𝔭` if on every `A i` it is the
localization at the inverse image of `𝔭`. -/
private lemma isLocalization_of_forall_comap {ι : Type*} {A : ι → Type u}
    [∀ i, CommRing (A i)] {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ψ : ∀ i, A i →+* R) (hψ : ∀ a b : R, ∃ i a' b', ψ i a' = a ∧ ψ i b' = b)
    (p : Ideal R) [p.IsPrime]
    (hloc : ∀ i, letI : Algebra (A i) S := ((algebraMap R S).comp (ψ i)).toAlgebra
      IsLocalization (p.comap (ψ i)).primeCompl S) :
    IsLocalization p.primeCompl S := by
  refine (isLocalization_iff _ _).2 ⟨fun s ↦ ?_, fun z ↦ ?_, fun {a b} h ↦ ?_⟩
  · obtain ⟨i, a, _, ha, -⟩ := hψ s.1 s.1
    let := ((algebraMap R S).comp (ψ i)).toAlgebra
    have := hloc i
    rw [← ha]
    exact IsLocalization.map_units S
      (⟨a, fun h ↦ s.2 (ha ▸ h)⟩ : (p.comap (ψ i)).primeCompl)
  · obtain ⟨i, -⟩ := hψ 0 0
    let := ((algebraMap R S).comp (ψ i)).toAlgebra
    have := hloc i
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (p.comap (ψ i)).primeCompl z
    exact ⟨⟨ψ i a, ⟨ψ i s.1, s.2⟩⟩, hs⟩
  · obtain ⟨i, a, b, rfl, rfl⟩ := hψ a b
    let := ((algebraMap R S).comp (ψ i)).toAlgebra
    have := hloc i
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := (p.comap (ψ i)).primeCompl) h
    exact ⟨⟨ψ i c.1, c.2⟩, by simpa using congrArg (ψ i) hc⟩

/-- The quasi-compact open neighbourhoods of a subset. -/
private def compactOpenNeighborhoods {X : Scheme.{u}} (E : Set X) :=
  {U : X.Opens // IsCompact (U : Set X) ∧ E ⊆ U}

/-- An intersection of quasi-compact opens has a quasi-compact open neighbourhood. -/
private lemma compactOpenNeighborhoods_nonempty {X : Scheme.{u}} {I : Type v}
    [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) :
    Nonempty (compactOpenNeighborhoods E) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⟨U i, hU i, ?_⟩⟩
  rw [hE]
  exact Set.iInter_subset _ i

/-- The quasi-compact open neighbourhoods of a subset of an ind-quasi-affine scheme are directed. -/
private lemma compactOpenNeighborhoods_directed {X : Scheme.{u}}
    [AlgebraicGeometry.IsIndQuasiAffine X] (E : Set X) :
    ∀ i j : compactOpenNeighborhoods E,
      ∃ k : compactOpenNeighborhoods E, (k.1 : Set X) ⊆ i.1 ∩ j.1 := by
  intro i j
  refine ⟨⟨i.1 ⊓ j.1, ?_, Set.subset_inter i.2.2 j.2.2⟩, ?_⟩
  · have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_isIndQuasiAffine X
    exact i.2.1.inter_of_isOpen j.2.1 i.1.isOpen j.1.isOpen
  · exact fun _ hx ↦ ⟨hx.1, hx.2⟩

/-- An intersection of quasi-compact opens is the intersection of its quasi-compact open
neighbourhoods. -/
private lemma compactOpenNeighborhoods_iInter {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) :
    E = ⋂ j : compactOpenNeighborhoods E, (j.1 : Set X) := by
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun j ↦ j.2.2 hx) fun x hx ↦ ?_
  rw [hE]
  exact Set.mem_iInter.mpr fun i ↦
    Set.mem_iInter.mp hx ⟨U i, hU i, hE ▸ Set.iInter_subset (fun k ↦ (U k : Set X)) i⟩

/-- The locally ringed space `(E, 𝒪_X|_E)` on a subset `E`, with the inverse image of `𝒪_X`. -/
noncomputable def subsetLocallyRingedSpace (X : LocallyRingedSpace.{u}) (E : Set X) :
    LocallyRingedSpace.{u} where
  toSheafedSpace :=
    { carrier := TopCat.of E
      presheaf :=
        ((TopCat.Sheaf.pullback CommRingCat.{u}
          (DCAG.subsetInclusion X.toTopCat E)).obj X.sheaf).obj
      IsSheaf :=
        ((TopCat.Sheaf.pullback CommRingCat.{u}
          (DCAG.subsetInclusion X.toTopCat E)).obj X.sheaf).2 }
  isLocalRing x :=
    have : IsLocalRing (X.sheaf.presheaf.stalk (DCAG.subsetInclusion X.toTopCat E x)) :=
      X.isLocalRing x.1
    (stalkIsoOfPullbackSheaf (DCAG.subsetInclusion X.toTopCat E) X.sheaf
      x).symm.commRingCatIsoToRingEquiv.isLocalRing

/-- The morphism `(E, 𝒪_X|_E) ⟶ (X, 𝒪_X)`. -/
noncomputable def ofSubset (X : LocallyRingedSpace.{u}) (E : Set X) :
    (subsetLocallyRingedSpace X E).toPresheafedSpace ⟶ X.toPresheafedSpace :=
  { base := DCAG.subsetInclusion X.toTopCat E
    c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
      (DCAG.subsetInclusion X.toTopCat E)).unit.app X.sheaf).hom }

/-- The morphism `(E, 𝒪_X|_E) ⟶ (X, 𝒪_X)` is an isomorphism on stalks. -/
lemma isIso_ofSubset_stalkMap (Y : LocallyRingedSpace.{u}) (E : Set Y)
    (x : ↑(subsetLocallyRingedSpace Y E).toTopCat) :
    IsIso ((ofSubset Y E).stalkMap x) := by
  let i := DCAG.subsetInclusion Y.toTopCat E
  let e := stalkIsoOfPullbackSheaf i Y.sheaf x
  have he : (ofSubset Y E).stalkMap x = e.inv := by
    refine TopCat.Presheaf.stalk_hom_ext Y.presheaf fun V hx ↦ ?_
    refine (PresheafedSpace.stalkMap_germ (ofSubset Y E) V x hx).trans ?_
    ext s
    exact (stalkIsoOfPullbackSheaf_inv_germ i Y.sheaf x V hx s).symm
  rw [he]
  exact ⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩

/-- The map of spaces `X ⟶ E` of a morphism `X ⟶ Y` with image in `E`. -/
private def subsetFactorBase {X Y : LocallyRingedSpace.{u}}
    (E : Set Y) (f : X ⟶ Y) (h : ∀ x, f.base x ∈ E) :
    (X.toPresheafedSpace : TopCat) ⟶
      ((subsetLocallyRingedSpace Y E).toPresheafedSpace : TopCat) :=
  TopCat.ofHom ⟨fun x ↦ ⟨f.base x, h x⟩, f.base.hom.2.subtype_mk h⟩

/-- The morphism `X ⟶ (E, 𝒪_Y|_E)` of a morphism `X ⟶ Y` with image in `E`. -/
private noncomputable def subsetFactorHom {X Y : LocallyRingedSpace.{u}}
    (E : Set Y) (f : X ⟶ Y) (h : ∀ x, f.base x ∈ E) :
    X.toPresheafedSpace ⟶ (subsetLocallyRingedSpace Y E).toPresheafedSpace := by
  let i := (ofSubset Y E).base
  let g := subsetFactorBase E f h
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat i
  exact ⟨g, ((adj.homEquiv Y.sheaf ((TopCat.Sheaf.pushforward CommRingCat g).obj X.sheaf)).symm
    ⟨f.toHom.c⟩).hom⟩

/-- `subsetFactorHom` factors the morphism. -/
private lemma subsetFactorHom_comp {X Y : LocallyRingedSpace.{u}}
    (E : Set Y) (f : X ⟶ Y) (h : ∀ x, f.base x ∈ E) :
    subsetFactorHom E f h ≫ ofSubset Y E = f.toHom := by
  let i := (ofSubset Y E).base
  let g := subsetFactorBase E f h
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat i
  let c : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat i).obj
    ((TopCat.Sheaf.pushforward CommRingCat g).obj X.sheaf) := ⟨f.toHom.c⟩
  have hc := (adj.homEquiv_unit (f := (adj.homEquiv _ _).symm c)).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply c)
  exact PresheafedSpace.hext _ _ rfl (heq_of_eq (congrArg (·.hom) hc))

/-- A morphism `Z ⟶ Y` that is a homeomorphism onto a subset `S` and an isomorphism on stalks is an
isomorphism to `(S, 𝒪_Y|_S)`. -/
private theorem exists_iso_subsetLocallyRingedSpace {Z Y : LocallyRingedSpace.{u}} (S : Set Y)
    (f : Z ⟶ Y) (hfS : ∀ z, f.base z ∈ S) (hinj : Function.Injective f.base)
    (hsurj : ∀ y ∈ S, ∃ z, f.base z = y)
    (hopen : IsOpenMap fun z ↦ (⟨f.base z, hfS z⟩ : S))
    (hstalk : ∀ z, IsIso (f.stalkMap z)) :
    ∃ e : Z ≅ subsetLocallyRingedSpace Y S, e.hom.toHom ≫ ofSubset Y S = f.toHom := by
  let gP := subsetFactorHom S f hfS
  have hfac := subsetFactorHom_comp S f hfS
  let gS : Z.toSheafedSpace ⟶ (subsetLocallyRingedSpace Y S).toSheafedSpace :=
    SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage gP
  have hiso (x : Z) : IsIso (gS.hom.stalkMap x) := by
    have h : IsIso ((gP ≫ ofSubset Y S).stalkMap x) := by rw [hfac]; exact hstalk x
    rw [PresheafedSpace.stalkMap.comp] at h
    have h' : IsIso ((ofSubset Y S).stalkMap (gP.base x) ≫ gS.hom.stalkMap x) := h
    have := isIso_ofSubset_stalkMap Y S (gP.base x)
    exact IsIso.of_isIso_comp_left ((ofSubset Y S).stalkMap (gP.base x)) (gS.hom.stalkMap x)
  let g : Z ⟶ subsetLocallyRingedSpace Y S := LocallyRingedSpace.homMk gS fun x ↦ by
    have := hiso x
    exact isLocalHom_of_isIso _
  have hbaseSurj : Function.Surjective g.base := fun y ↦
    (hsurj y.1 y.2).imp fun _ hx ↦ Subtype.ext hx
  have hbaseInj : Function.Injective g.base := fun x y h ↦ hinj (congrArg Subtype.val h)
  have hbaseOpen : Topology.IsOpenEmbedding g.base.hom :=
    .of_continuous_injective_isOpenMap g.base.hom.2 hbaseInj hopen
  let : ∀ x, IsIso (g.stalkMap x) := hiso
  have : Epi g.base := (TopCat.epi_iff_surjective g.base).2 hbaseSurj
  let : LocallyRingedSpace.IsOpenImmersion g :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso g hbaseOpen
  let : IsIso g := LocallyRingedSpace.IsOpenImmersion.to_iso g
  exact ⟨asIso g, hfac⟩

/-- The local ring of a quasi-affine scheme at `x` is the localization of the ring of global
functions at the prime of `x`. -/
private lemma isLocalization_toSpecΓ_stalk {U : Scheme.{u}} [U.IsQuasiAffine]
    (x : U) :
    let y : Spec Γ(U, ⊤) := U.toSpecΓ.base x
    letI : y.asIdeal.IsPrime := y.2
    letI : Algebra Γ(U, ⊤) (U.presheaf.stalk x) :=
      (U.presheaf.Γgerm x).hom.toAlgebra
    IsLocalization y.asIdeal.primeCompl (U.presheaf.stalk x) := by
  let y : Spec Γ(U, ⊤) := U.toSpecΓ.base x
  let : y.asIdeal.IsPrime := y.2
  have hstalk : IsIso (U.toSpecΓ.toPshHom.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion U.toSpecΓ from inferInstance)).2 x
  let e : (Spec.toLocallyRingedSpace.obj (op Γ(U, ⊤))).presheaf.stalk y ≅
      U.toLocallyRingedSpace.presheaf.stalk x :=
    @asIso _ _ _ _ (U.toSpecΓ.toPshHom.stalkMap x) hstalk
  let : Algebra Γ(U, ⊤)
      ((Spec.toLocallyRingedSpace.obj (op Γ(U, ⊤))).presheaf.stalk y) :=
    StructureSheaf.stalkAlgebra (Γ(U, ⊤)) y
  let : IsLocalization.AtPrime
      ((Spec.toLocallyRingedSpace.obj (op Γ(U, ⊤))).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (R := Γ(U, ⊤)) y
  let : Algebra Γ(U, ⊤) (U.presheaf.stalk x) := (U.presheaf.Γgerm x).hom.toAlgebra
  have hmap : StructureSheaf.toStalk Γ(U, ⊤) y ≫ e.hom = U.presheaf.Γgerm x := by
    change StructureSheaf.toStalk (U.presheaf.obj (op ⊤)) (U.toSpecΓ.base x) ≫
      U.toSpecΓ.toPshHom.stalkMap x = U.presheaf.Γgerm x
    exact LocallyRingedSpace.toStalk_stalkMap_toΓSpec U.toLocallyRingedSpace x
  let ee : ((Spec.toLocallyRingedSpace.obj (op Γ(U, ⊤))).presheaf.stalk y) ≃ₐ[Γ(U, ⊤)]
      (U.presheaf.stalk x) := AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun r ↦
    congrArg (fun q : CommRingCat.of Γ(U, ⊤) ⟶ CommRingCat.of (U.presheaf.stalk x) ↦ q r) hmap
  exact IsLocalization.isLocalization_of_algEquiv y.asIdeal.primeCompl ee

/-- Restriction of functions from `W j` to `E` respects germs. -/
private lemma stageToSubset_germ {X : Scheme.{u}} {J : Type u}
    (W : J → X.Opens) (E : Set X) (hE : ∀ j, E ⊆ W j) (j : J)
    (x : E) (r : Γ(X, W j)) :
    let Z := subsetLocallyRingedSpace X.toLocallyRingedSpace E
    (stalkIsoOfPullbackSheaf (DCAG.subsetInclusion (TopCat.of X) E)
      X.toLocallyRingedSpace.sheaf ⟨x.1, x.2⟩).hom
      (Z.presheaf.Γgerm ⟨x.1, x.2⟩
        (Scheme.stageToSubset X W E hE ⟨j⟩ r)) =
      X.toLocallyRingedSpace.presheaf.germ (W j) x.1 (hE j x.2) r := by
  dsimp only
  let z : ↑(TopCat.of E) := x
  let f := DCAG.subsetInclusion (TopCat.of X) E
  let H := (TopCat.Sheaf.pullback CommRingCat f).obj X.toLocallyRingedSpace.sheaf
  let t := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app
    X.toLocallyRingedSpace.sheaf).hom.app (op (W j)) r
  let iTop : (⊤ : Opens E) ⟶ (Opens.map f).obj (W j) := homOfLE
    (by intro y hy; exact hE j y.2)
  let e := stalkIsoOfPullbackSheaf f X.toLocallyRingedSpace.sheaf z
  have hstageGerm :
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.Γgerm z
          (Scheme.stageToSubset X W E hE ⟨j⟩ r) =
        H.presheaf.germ ((Opens.map f).obj (W j)) z
          (show z ∈ (Opens.map f).obj (W j) from hE j x.2) t := by
    have hres := H.presheaf.germ_res_apply iTop z (by trivial) t
    change H.presheaf.germ ⊤ z (by trivial) (H.presheaf.map iTop.op t) = _
    exact hres
  have hpull := stalkIsoOfPullbackSheaf_inv_germ f X.toLocallyRingedSpace.sheaf
    z (W j) (show f z ∈ W j from hE j x.2) r
  have h1 := congrArg e.hom hstageGerm
  have h2 := (congrArg e.hom hpull.symm).trans (CategoryTheory.Iso.inv_hom_id_apply e _)
  exact h1.trans h2

/-- The isomorphism of the stalks of an open `U` and of `X` respects the germs of functions on `U`.
-/
private lemma stalkIso_Γgerm {X : Scheme.{u}} (U : X.Opens) (x : U) (r : Γ(X, U)) :
    (U.stalkIso x).hom (U.toScheme.presheaf.Γgerm x (U.topIso.inv r)) =
      X.presheaf.germ U x.1 x.2 r :=
  have h := congrArg (fun g ↦ g (U.topIso.inv r)) (U.germ_stalkIso_hom x (V := ⊤) trivial)
  h.trans (X.presheaf.germ_res_apply (eqToHom U.ι_image_top) x.1 ⟨x, trivial, rfl⟩ r)

/-- A function on `W j` is a unit at `x ∈ E` if and only if its restriction to `E` is. -/
private lemma isUnit_Γgerm_stageToSubset_iff {X : Scheme.{u}} {J : Type u} (W : J → X.Opens)
    (E : Set X) (hE : ∀ j, E ⊆ W j) (j : J) (x : E) (r : Γ(X, W j)) :
    IsUnit ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.Γgerm ⟨x.1, x.2⟩
        (X.stageToSubset W E hE ⟨j⟩ r)) ↔
      IsUnit ((W j).toScheme.toLocallyRingedSpace.presheaf.Γgerm
        (⟨x.1, hE j x.2⟩ : (W j).toScheme) ((W j).topIso.inv r)) := by
  let eZ := stalkIsoOfPullbackSheaf (DCAG.subsetInclusion (TopCat.of X) E)
    X.toLocallyRingedSpace.sheaf ⟨x.1, x.2⟩
  let eU := (W j).stalkIso ⟨x.1, hE j x.2⟩
  have hgerm := (stageToSubset_germ W E hE j x r).trans
    (stalkIso_Γgerm (W j) ⟨x.1, hE j x.2⟩ r).symm
  exact (isUnit_map_iff eZ.commRingCatIsoToRingEquiv _).symm.trans
    ((congrArg IsUnit hgerm).to_iff.trans (isUnit_map_iff eU.commRingCatIsoToRingEquiv _))

/-- The morphisms `E ⟶ Spec Γ(E, 𝒪_X) ⟶ Spec Γ(W i, 𝒪_X)` and `E ⟶ W i ⟶ Spec Γ(W i, 𝒪_X)` agree on
points. -/
private lemma Scheme.spec_stageToSubset_base_toΓSpec {X : Scheme.{u}} {J : Type u} (W : J → X.Opens)
    (E : Set X) (hE : ∀ j, E ⊆ W j) (i : intersectionIndex W) (x : E) :
    (Scheme.Spec.map (X.stageToSubset W E hE i).op).base
        ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base x) =
      (W i.val).toSpecΓ.base ⟨x.1, hE i.val x.2⟩ := by
  let Z := subsetLocallyRingedSpace X.toLocallyRingedSpace E
  let U := (W i.val).toScheme
  refine PrimeSpectrum.ext (Ideal.ext fun r ↦ not_iff_not.1 ?_)
  exact (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk Z (X.stageToSubset W E hE i r) x).trans
    ((isUnit_Γgerm_stageToSubset_iff W E hE i.val x r).trans
      (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk U.toLocallyRingedSpace
        ((W i.val).topIso.inv r) ⟨x.1, hE i.val x.2⟩).symm)

/-- For quasi-affine opens `U ⊆ V`, `U` is the inverse image of `V` under `Spec Γ(U, 𝒪_X) ⟶ Spec
Γ(V, 𝒪_X)`. -/
private lemma isPullback_opens_toSpecΓ {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) [U.toScheme.IsQuasiAffine] [V.toScheme.IsQuasiAffine] :
    IsPullback (𝟙 U.toScheme) U.toSpecΓ
      (X.homOfLE h ≫ V.toSpecΓ)
      (Scheme.Spec.map (X.presheaf.map (homOfLE h).op).op) := by
  let f := X.homOfLE h
  let eU := Scheme.Spec.mapIso U.topIso.symm.op
  let eV := Scheme.Spec.mapIso V.topIso.symm.op
  have H := isPullback_id_toSpecΓ_of_isOpenImmersion
    U.toScheme V.toScheme f
  have hring : V.topIso.inv ≫ f.appTop =
      X.presheaf.map (homOfLE h).op ≫ U.topIso.inv := by
    calc
      V.topIso.inv ≫ f.appTop =
          (V.topIso.inv ≫ f.appTop ≫ U.topIso.hom) ≫ U.topIso.inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = X.presheaf.map (homOfLE h).op ≫ U.topIso.inv := by
        rw [AlgebraicGeometry.opens_topIso_naturality h]
  have hcomm : Scheme.Spec.map f.appTop.op ≫ eV.hom =
      eU.hom ≫ Scheme.Spec.map (X.presheaf.map (homOfLE h).op).op := by
    dsimp [eU, eV]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  exact H.of_iso (Iso.refl _) (Iso.refl _) eU eV rfl rfl rfl hcomm

/-- For quasi-affine opens `V ⊆ U`, the square of `V ⟶ U` and `Spec Γ(V, 𝒪_X) ⟶ Spec Γ(U, 𝒪_X)`
commutes on points. -/
private lemma spec_map_res_toSpecΓ_base {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    [U.toScheme.IsQuasiAffine] [V.toScheme.IsQuasiAffine] (x : V) :
    (Scheme.Spec.map (X.presheaf.map (homOfLE h).op).op).base (V.toSpecΓ.base x) =
      U.toSpecΓ.base ⟨x.1, h x.2⟩ := by
  have h₁ : X.homOfLE h x = ⟨x.1, h x.2⟩ := Subtype.ext (X.homOfLE_apply h x)
  have h₂ := congrArg (fun q : V.toScheme ⟶ Spec Γ(X, U) ↦ q x) (isPullback_opens_toSpecΓ h).w
  rw [← h₁]
  exact ((congrArg (fun q : V.toScheme ⟶ _ ↦ q x) (Category.id_comp _)).symm.trans h₂).symm

/-- For a quasi-compact open `U` of an ind-quasi-affine scheme, `U ⟶ Spec Γ(U, 𝒪_X)` is injective.
-/
private lemma val_eq_of_toSpecΓ_base_eq {X : Scheme.{u}} [IsIndQuasiAffine X] {U : X.Opens}
    (hU : IsCompact (U : Set X)) {x y : U} (h : U.toSpecΓ.base x = U.toSpecΓ.base y) :
    x.1 = y.1 := by
  have := isOpenImmersion_toSpecΓ_of_isIndQuasiAffine X U hU
  exact congrArg (fun z : U ↦ (z : X)) (U.toSpecΓ.isOpenEmbedding.injective h)

/-- Let `V ⊆ U` be quasi-affine opens and `x ∈ V`. A point of `Spec Γ(V, 𝒪_X)` whose image in `Spec
Γ(U, 𝒪_X)` is that of `x` is the image of `x`. -/
private lemma eq_toSpecΓ_of_spec_map_res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    [U.toScheme.IsQuasiAffine] [V.toScheme.IsQuasiAffine] (a : Spec Γ(X, V)) (x : V)
    (hax : (Scheme.Spec.map (X.presheaf.map (homOfLE h).op).op).base a =
      U.toSpecΓ.base ⟨x.1, h x.2⟩) :
    a = V.toSpecΓ.base x := by
  have h₁ : X.homOfLE h x = ⟨x.1, h x.2⟩ := Subtype.ext (X.homOfLE_apply h x)
  obtain ⟨z, rfl, hz⟩ := Scheme.exists_preimage_of_isPullback (isPullback_opens_toSpecΓ h) x a
    ((Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ h₁).trans hax.symm))
  exact hz.symm

/-- The restriction `Γ(V, 𝒪_X) ⟶ Γ(E, 𝒪_X)`, for `E ⊆ V`. -/
def Scheme.openToSubset (X : Scheme.{u}) (V : X.Opens) (E : Set X) (hE : E ⊆ (V : Set X)) :
    Γ(X, V) ⟶ X.sectionsRingOnSubset E :=
  X.stageToSubset (fun _ : PUnit.{u + 1} ↦ V) E (fun _ ↦ hE) ⟨PUnit.unit⟩

/-- Let `E` be the intersection of a directed family of quasi-compact opens `W j`. Any two functions
on `E` are restrictions of functions on one `W j`. -/
private lemma Scheme.exists_stageToSubset_eq {X : Scheme.{u}} [QuasiSeparatedSpace X]
    {J : Type u} [Nonempty J] (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X))
    (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j) (E : Set X) (hEq : E = ⋂ j, (W j : Set X))
    (hE : ∀ j, E ⊆ W j) (a b : X.sectionsRingOnSubset E) :
    ∃ (j : intersectionIndex W) (a' b' : Γ(X, W j.val)),
      X.stageToSubset W E hE j a' = a ∧ X.stageToSubset W E hE j b' = b := by
  have := filtered_intersectionIndex W hdir
  obtain ⟨e, he⟩ := colimit_sectionsRing_iso_sectionsRingOnSubset X W hW hdir E hEq
  have h (r) : ∃ j s, X.stageToSubset W E hE j s = r := by
    obtain ⟨j, s, hs⟩ := Concrete.colimit_exists_rep (Scheme.sectionsRingDiagram X W) (e.inv r)
    exact ⟨j, s, (congrArg (fun g ↦ g s) (he j)).symm.trans
      ((congrArg e.hom hs).trans (Iso.inv_hom_id_apply e r))⟩
  obtain ⟨i, a, rfl⟩ := h a
  obtain ⟨j, b, rfl⟩ := h b
  obtain ⟨k, hk⟩ := hdir i.val j.val
  let f : i ⟶ ⟨k⟩ := homOfLE (Set.subset_inter_iff.mp hk).1
  let g : j ⟶ ⟨k⟩ := homOfLE (Set.subset_inter_iff.mp hk).2
  exact ⟨⟨k⟩, (Scheme.sectionsRingDiagram X W).map f a, (Scheme.sectionsRingDiagram X W).map g b,
    congrArg (fun q ↦ q a) (X.sectionsRingDiagram_map_stageToSubset W E hE f),
    congrArg (fun q ↦ q b) (X.sectionsRingDiagram_map_stageToSubset W E hE g)⟩

/-- The morphisms `Spec Γ(E, 𝒪_X) ⟶ Spec Γ(W j, 𝒪_X)` are compatible, on points. -/
private lemma Scheme.spec_map_res_spec_stageToSubset_base {X : Scheme.{u}}
    {J : Type u} (W : J → X.Opens) (E : Set X)
    (hE : ∀ j, E ⊆ W j) {i j : J} (h : W j ≤ W i) (y : Spec (X.sectionsRingOnSubset E)) :
    (Scheme.Spec.map (X.presheaf.map (homOfLE h).op).op).base
        ((Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base y) =
      (Scheme.Spec.map (X.stageToSubset W E hE ⟨i⟩).op).base y := by
  have h' : (Scheme.Spec.map ((Scheme.sectionsRingDiagram X W).map
      (homOfLE h : (⟨i⟩ : intersectionIndex W) ⟶ ⟨j⟩) ≫ X.stageToSubset W E hE ⟨j⟩).op).base y =
      (Scheme.Spec.map (X.stageToSubset W E hE ⟨i⟩).op).base y := by
    rw [Scheme.sectionsRingDiagram_map_stageToSubset]
  rw [op_comp, Functor.map_comp, Scheme.Hom.comp_base] at h'
  exact h'

/-- Let `E` be the intersection of a directed family of quasi-compact opens `W j`. Two points of
`Spec Γ(E, 𝒪_X)` are equal if their images in all `Spec Γ(W j, 𝒪_X)` are. -/
private lemma Scheme.eq_of_spec_stageToSubset_base_eq {X : Scheme.{u}} [QuasiSeparatedSpace X]
    {J : Type u} [Nonempty J] (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X))
    (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j) (E : Set X) (hEq : E = ⋂ j, (W j : Set X))
    (hE : ∀ j, E ⊆ W j) {y y' : Spec (X.sectionsRingOnSubset E)}
    (h : ∀ j, (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base y =
      (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base y') :
    y = y' := by
  refine PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)
  obtain ⟨j, s, _, rfl, -⟩ := Scheme.exists_stageToSubset_eq W hW hdir E hEq hE r r
  exact Iff.of_eq (congrArg (fun q ↦ s ∈ q.asIdeal) (h j.val))

/-- If the image of `y` in `Spec Γ(W k, 𝒪_X)` is that of a point of `W k ⊆ W j`, then so is its
image in `Spec Γ(W j, 𝒪_X)`. -/
private lemma Scheme.spec_stageToSubset_base_eq_of_le {X : Scheme.{u}} [IsIndQuasiAffine X]
    {J : Type u} (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X)) (E : Set X)
    (hE : ∀ j, E ⊆ W j) {j k : J} (h : W k ≤ W j) (y : Spec (X.sectionsRingOnSubset E))
    (x : W k) (hy : (Scheme.Spec.map (X.stageToSubset W E hE ⟨k⟩).op).base y =
      (W k).toSpecΓ.base x) :
    (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base y =
      (W j).toSpecΓ.base ⟨x.1, h x.2⟩ := by
  have := IsIndQuasiAffine.isQuasiAffine (W k) (hW k)
  have := IsIndQuasiAffine.isQuasiAffine (W j) (hW j)
  rw [← spec_map_res_toSpecΓ_base h x, ← hy,
    Scheme.spec_map_res_spec_stageToSubset_base W E hE h]

/-- The local ring of `X` at a point `x` of a quasi-affine open `U` is the localization of `Γ(U,
𝒪_X)` at the prime of `x`. -/
private lemma isLocalization_germ {X : Scheme.{u}} (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (x : U) (y : PrimeSpectrum Γ(X, U)) (hy : U.toSpecΓ.base x = y) :
    letI : Algebra Γ(X, U) (X.presheaf.stalk x.1) := (X.presheaf.germ U x.1 x.2).hom.toAlgebra
    IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk x.1) := by
  subst hy
  let e : Γ(U.toScheme, ⊤) ≃+* Γ(X, U) := U.topIso.commRingCatIsoToRingEquiv
  let z : PrimeSpectrum Γ(U.toScheme, ⊤) := U.toScheme.toSpecΓ.base x
  let y : PrimeSpectrum Γ(X, U) := U.toSpecΓ.base x
  let : Algebra Γ(U.toScheme, ⊤) (U.toScheme.presheaf.stalk x) :=
    (U.toScheme.presheaf.Γgerm x).hom.toAlgebra
  have h : IsLocalization z.asIdeal.primeCompl (U.toScheme.presheaf.stalk x) :=
    isLocalization_toSpecΓ_stalk (U := U.toScheme) x
  let : Algebra Γ(X, U) (U.toScheme.presheaf.stalk x) :=
    ((U.toScheme.presheaf.Γgerm x).hom.comp e.symm.toRingHom).toAlgebra
  let : Algebra Γ(X, U) (X.presheaf.stalk x.1) := (X.presheaf.germ U x.1 x.2).hom.toAlgebra
  have hz : z.asIdeal.primeCompl.map e = y.asIdeal.primeCompl :=
    Submonoid.ext fun r ↦ Submonoid.mem_map_equiv (f := e.toMulEquiv)
  have : IsLocalization y.asIdeal.primeCompl (U.toScheme.presheaf.stalk x) :=
    hz ▸ IsLocalization.isLocalization_of_base_ringEquiv z.asIdeal.primeCompl _ e
  exact IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofRingEquiv (f := (U.stalkIso x).commRingCatIsoToRingEquiv) (stalkIso_Γgerm U x))

/-- The stalk of `𝒪_X|_E` at `x` is the localization of `Γ(W j, 𝒪_X)` at the prime of `x`, for a
quasi-compact open `W j` of an ind-quasi-affine scheme. -/
private lemma isLocalization_stalk_of_stage {X : Scheme.{u}} [IsIndQuasiAffine X] {J : Type u}
    (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X)) (E : Set X) (hEW : ∀ j, E ⊆ W j)
    (j : intersectionIndex W) (x : E) (y : PrimeSpectrum Γ(X, W j.val))
    (hy : (W j.val).toSpecΓ.base ⟨x.1, hEW j.val x.2⟩ = y) :
    letI : Algebra Γ(X, W j.val)
        ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.stalk x) :=
      (((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.Γgerm x).hom.comp
        (X.stageToSubset W E hEW j).hom).toAlgebra
    IsLocalization y.asIdeal.primeCompl
      ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.stalk x) := by
  have := IsIndQuasiAffine.isQuasiAffine (W j.val) (hW j.val)
  let e : (subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.stalk x ≃+*
      X.presheaf.stalk x.1 := (stalkIsoOfPullbackSheaf (DCAG.subsetInclusion (TopCat.of X) E)
    X.toLocallyRingedSpace.sheaf x).commRingCatIsoToRingEquiv
  let : Algebra Γ(X, W j.val) (X.presheaf.stalk x.1) :=
    (X.presheaf.germ (W j.val) x.1 (hEW j.val x.2)).hom.toAlgebra
  let : Algebra Γ(X, W j.val)
      ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.stalk x) :=
    (((subsetLocallyRingedSpace X.toLocallyRingedSpace E).presheaf.Γgerm x).hom.comp
      (X.stageToSubset W E hEW j).hom).toAlgebra
  have := isLocalization_germ (W j.val) ⟨x.1, hEW j.val x.2⟩ y hy
  exact IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofRingEquiv (f := e) (stageToSubset_germ W E hEW j.val x)).symm

/-- The morphism `Z ⟶ Spec Γ(Z, 𝒪_Z)` is an isomorphism on the stalk at `x` if the stalk is the
localization of `Γ(Z, 𝒪_Z)` at the prime of `x`. -/
private lemma isIso_stalkMap_identityToΓSpec_of_isLocalization (Z : LocallyRingedSpace.{u})
    (x : Z) (y : PrimeSpectrum (LocallyRingedSpace.Γ.obj (op Z))) (hy : Z.toΓSpec.base x = y)
    (hLoc : letI : Algebra (LocallyRingedSpace.Γ.obj (op Z)) (Z.presheaf.stalk x) :=
        (Z.presheaf.Γgerm x).hom.toAlgebra
      IsLocalization y.asIdeal.primeCompl (Z.presheaf.stalk x)) :
    IsIso ((identityToΓSpec.app Z).stalkMap x) := by
  subst hy
  let y : PrimeSpectrum (LocallyRingedSpace.Γ.obj (op Z)) := Z.toΓSpec.base x
  let R := LocallyRingedSpace.Γ.obj (op Z)
  let : Algebra R (Z.presheaf.stalk x) := (Z.presheaf.Γgerm x).hom.toAlgebra
  have : IsLocalization y.asIdeal.primeCompl ((Spec.structureSheaf R).presheaf.stalk y) :=
    StructureSheaf.IsLocalization.to_stalk (R := R) y
  have : IsLocalization y.asIdeal.primeCompl (Z.presheaf.stalk x) := hLoc
  let s : (Spec.structureSheaf R).presheaf.stalk y →+* Z.presheaf.stalk x :=
    (Z.toΓSpecSheafedSpace.hom.stalkMap x).hom
  have hs : s.comp (algebraMap R _) = algebraMap R _ :=
    congrArg CommRingCat.Hom.hom (LocallyRingedSpace.toStalk_stalkMap_toΓSpec Z x)
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (IsLocalization.bijective y.asIdeal.primeCompl s hs)

/-- Let `E` be the intersection of a directed family of quasi-compact opens of an ind-quasi-affine
scheme. Then `E ⟶ Spec Γ(E, 𝒪_X)` is an isomorphism on stalks. -/
private theorem isIso_stalkMap_identityToΓSpec_subset {X : Scheme.{u}} [IsIndQuasiAffine X]
    {J : Type u} [Nonempty J] (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X))
    (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j) (E : Set X) (hE : E = ⋂ j, (W j : Set X))
    (x : E) :
    IsIso ((identityToΓSpec.app (subsetLocallyRingedSpace X.toLocallyRingedSpace E)).stalkMap
      x) := by
  let Z := subsetLocallyRingedSpace X.toLocallyRingedSpace E
  have hEW (j : J) : E ⊆ W j := hE ▸ Set.iInter_subset _ j
  have := quasiSeparatedSpace_of_isIndQuasiAffine X
  let y : PrimeSpectrum (X.sectionsRingOnSubset E) := Z.toΓSpec.base x
  refine isIso_stalkMap_identityToΓSpec_of_isLocalization Z x y rfl ?_
  let : Algebra (X.sectionsRingOnSubset E) (Z.presheaf.stalk x) :=
    (Z.presheaf.Γgerm x).hom.toAlgebra
  exact isLocalization_of_forall_comap (fun j ↦ (X.stageToSubset W E hEW j).hom)
    (Scheme.exists_stageToSubset_eq W hW hdir E hE hEW) y.asIdeal fun j ↦
      isLocalization_stalk_of_stage W hW E hEW j x
        (PrimeSpectrum.comap (X.stageToSubset W E hEW j).hom y)
        (Scheme.spec_stageToSubset_base_toΓSpec W E hEW j x).symm

/-- Let the family `W` be directed upwards. If the images of a point of `Spec Γ(E, 𝒪_X)` in two
`Spec Γ(W j, 𝒪_X)` come from points of the `W j`, then these are the same point of `X`. -/
private lemma Scheme.val_eq_of_spec_stageToSubset_base_eq {X : Scheme.{u}} [IsIndQuasiAffine X]
    {J : Type u} (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X)) (E : Set X)
    (hE : ∀ j, E ⊆ W j) (hup : ∀ i j, ∃ k, W i ≤ W k ∧ W j ≤ W k)
    {y : Spec (X.sectionsRingOnSubset E)} {i j : J} {xi : W i} {xj : W j}
    (hi : (W i).toSpecΓ.base xi = (Scheme.Spec.map (X.stageToSubset W E hE ⟨i⟩).op).base y)
    (hj : (W j).toSpecΓ.base xj = (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base y) :
    xi.1 = xj.1 := by
  obtain ⟨k, hik, hjk⟩ := hup i j
  exact val_eq_of_toSpecΓ_base_eq (hW k) (x := ⟨xi.1, hik xi.2⟩) (y := ⟨xj.1, hjk xj.2⟩)
    ((Scheme.spec_stageToSubset_base_eq_of_le W hW E hE hik y xi hi.symm).symm.trans
      (Scheme.spec_stageToSubset_base_eq_of_le W hW E hE hjk y xj hj.symm))

/-- Let the family `W` be directed upwards. A point of `Spec Γ(E, 𝒪_X)` whose image in one `Spec Γ(W
j, 𝒪_X)` is that of a point of `E` is the image of this point. -/
private lemma Scheme.toΓSpec_eq_of_spec_stageToSubset_base {X : Scheme.{u}}
    [IsIndQuasiAffine X]
    {J : Type u} [Nonempty J] (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X))
    (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j) (E : Set X) (hEq : E = ⋂ j, (W j : Set X))
    (hE : ∀ j, E ⊆ W j) (hup : ∀ i j, ∃ k, W i ≤ W k ∧ W j ≤ W k)
    (y : Spec (X.sectionsRingOnSubset E)) (j₀ : J) (x : E)
    (hx : (W j₀).toSpecΓ.base ⟨x.1, hE j₀ x.2⟩ =
      (Scheme.Spec.map (X.stageToSubset W E hE ⟨j₀⟩).op).base y) :
    (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base x = y := by
  have := quasiSeparatedSpace_of_isIndQuasiAffine X
  refine (Scheme.eq_of_spec_stageToSubset_base_eq W hW hdir E hEq hE (y := y) fun j ↦ ?_).symm
  obtain ⟨k, hik, hjk⟩ := hup j₀ j
  have := IsIndQuasiAffine.isQuasiAffine (W k) (hW k)
  have := IsIndQuasiAffine.isQuasiAffine (W j) (hW j)
  have h := (Scheme.spec_map_res_spec_stageToSubset_base W E hE hjk y).trans
    (Scheme.spec_stageToSubset_base_eq_of_le W hW E hE hik y _ hx.symm)
  rw [eq_toSpecΓ_of_spec_map_res hjk _ ⟨x.1, hE j x.2⟩ h]
  exact (Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨j⟩ x).symm

/-- For `O ⊆ E`, the image of `O` in `Spec Γ(E, 𝒪_X)` is the inverse image of its image in `Spec Γ(W
j, 𝒪_X)`. -/
private lemma Scheme.preimage_spec_stageToSubset_base_image_toSpecΓ {X : Scheme.{u}}
    [IsIndQuasiAffine X] {J : Type u} [Nonempty J] (W : J → X.Opens)
    (hW : ∀ j, IsCompact (W j : Set X)) (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j)
    (E : Set X) (hEq : E = ⋂ j, (W j : Set X)) (hE : ∀ j, E ⊆ W j)
    (hup : ∀ i j, ∃ k, W i ≤ W k ∧ W j ≤ W k) (j : J) {O : Set X} (hOE : O ⊆ E) :
    (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base ⁻¹'
        ((W j).toSpecΓ.base '' {x : W j | (x : X) ∈ O}) =
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base ''
        {x : E | (x : X) ∈ O} := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, hzO, hzy⟩
    exact ⟨⟨z.1, hOE hzO⟩, hzO, Scheme.toΓSpec_eq_of_spec_stageToSubset_base W hW hdir E hEq hE
      hup y j ⟨z.1, hOE hzO⟩ hzy⟩
  · rintro y ⟨x, hxO, rfl⟩
    exact ⟨⟨x.1, hE j x.2⟩, hxO, (Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨j⟩ x).symm⟩

/-- Let `E` be in a quasi-compact open of an ind-quasi-affine scheme. Then `E ⟶ Spec Γ(E, 𝒪_X)` is
injective. -/
private lemma Scheme.toΓSpec_base_injective_subset {X : Scheme.{u}} [IsIndQuasiAffine X]
    {J : Type u}
    (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X)) (E : Set X) (hE : ∀ j, E ⊆ W j)
    (j : J) :
    Function.Injective (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base := by
  intro x y hxy
  exact Subtype.ext <| val_eq_of_toSpecΓ_base_eq (hW j) (x := ⟨x.1, hE j x.2⟩)
    (y := ⟨y.1, hE j y.2⟩)
    ((Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨j⟩ x).symm.trans
      ((congrArg (fun z ↦ (Scheme.Spec.map (X.stageToSubset W E hE ⟨j⟩).op).base z) hxy).trans
        (Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨j⟩ y)))

/-- Let `E ⊆ U`, and let `g : E ⟶ Y` have image `S`. If `q ∘ g` is the restriction of an open
embedding of `U` for a continuous map `q`, then `g : E ⟶ S` is open. -/
private theorem isOpenMap_codRestrict_of_comp_eq {X Y T : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace T] {E U : Set X} (hEU : E ⊆ U) (S : Set Y)
    (g : E → Y) (hgS : ∀ x, g x ∈ S) (hsurj : ∀ y ∈ S, ∃ x, g x = y) {q : Y → T}
    (hq : Continuous q) {e : U → T} (he : Topology.IsOpenEmbedding e)
    (hcomp : ∀ x, q (g x) = e ⟨x.1, hEU x.2⟩) :
    IsOpenMap fun x ↦ (⟨g x, hgS x⟩ : S) := by
  intro A hA
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hA
  refine isOpen_induced_iff.mpr ⟨q ⁻¹' (e '' {z | (z : X) ∈ O}),
    (he.isOpenMap _ (hO.preimage continuous_subtype_val)).preimage hq, ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨z, hzO, hz⟩
    obtain ⟨x, rfl⟩ := hsurj y hy
    have hv : (⟨x.1, hEU x.2⟩ : U) = z := he.injective ((hcomp x).symm.trans hz.symm)
    exact ⟨x, by rwa [← hv] at hzO, rfl⟩
  · rintro ⟨x, hxO, hx⟩
    obtain rfl : g x = y := congrArg Subtype.val hx
    exact ⟨⟨x.1, hEU x.2⟩, hxO, (hcomp x).symm⟩

/-- The points of `Spec Γ(E, 𝒪_X)` whose image in `Spec R` is in a quasi-compact open `U ⟶ Spec R`
form a quasi-compact open. -/
private lemma isCompact_isOpen_preimage_range_toSpecΓ {X : Scheme.{u}} [IsIndQuasiAffine X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) {R : CommRingCat.{u}} (f : Γ(X, U) ⟶ R) :
    IsCompact ((Scheme.Spec.map f.op).base ⁻¹' Set.range U.toSpecΓ.base) ∧
      IsOpen ((Scheme.Spec.map f.op).base ⁻¹' Set.range U.toSpecΓ.base) := by
  have := isOpenImmersion_toSpecΓ_of_isIndQuasiAffine X U hU
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hr : IsOpen (Set.range U.toSpecΓ.base) := U.toSpecΓ.isOpenEmbedding.isOpen_range
  exact ⟨(inferInstance : QuasiCompact (Scheme.Spec.map f.op)).isCompact_preimage _ hr
    (isCompact_range U.toSpecΓ.continuous), hr.preimage (Scheme.Spec.map f.op).continuous⟩

/-- Let `E` be the intersection of a directed family `W` of quasi-compact opens of an
ind-quasi-affine scheme, and of the opens `W (a i)`. Then `E ⟶ Spec Γ(E, 𝒪_X)` is an isomorphism to
the intersection of the inverse images of the `W (a i)`. -/
private theorem exists_iso_iInter_preimage_range {X : Scheme.{u}} [IsIndQuasiAffine X]
    {J : Type u} [Nonempty J] (W : J → X.Opens) (hW : ∀ j, IsCompact (W j : Set X))
    (hdir : ∀ i j, ∃ k, (W k : Set X) ⊆ W i ∩ W j) (E : Set X) (hEq : E = ⋂ j, (W j : Set X))
    (hE : ∀ j, E ⊆ W j) (hup : ∀ i j, ∃ k, W i ≤ W k ∧ W j ≤ W k)
    {I : Type v} [Nonempty I] (a : I → J) (ha : ⋂ i, (W (a i) : Set X) ⊆ E) :
    let Z := subsetLocallyRingedSpace X.toLocallyRingedSpace E
    let Y := Spec.toLocallyRingedSpace.obj (op (LocallyRingedSpace.Γ.obj (op Z)))
    let S : Set Y := ⋂ i, (Scheme.Spec.map (X.stageToSubset W E hE ⟨a i⟩).op).base ⁻¹'
      Set.range (W (a i)).toSpecΓ.base
    ∃ e : Z ≅ subsetLocallyRingedSpace Y S,
      e.hom.toHom ≫ ofSubset Y S = (identityToΓSpec.app Z).toHom := by
  intro Z Y S
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hcompat (i : I) (x : E) := Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨a i⟩ x
  have hS (z : Z) : (identityToΓSpec.app Z).base z ∈ S :=
    Set.mem_iInter.mpr fun i ↦ ⟨_, (hcompat i z).symm⟩
  have hsurj (y : Y) (hy : y ∈ S) : ∃ x : E, Z.toΓSpec.base x = y := by
    obtain ⟨x₀, hx₀⟩ := Set.mem_iInter.mp hy i₀
    have hx₀E : x₀.1 ∈ E := ha <| Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hy i).elim
      fun xi hxi ↦ Scheme.val_eq_of_spec_stageToSubset_base_eq W hW E hE hup hxi hx₀ ▸ xi.2
    exact ⟨⟨x₀.1, hx₀E⟩, Scheme.toΓSpec_eq_of_spec_stageToSubset_base W hW hdir E hEq hE hup y
      (a i₀) ⟨x₀.1, hx₀E⟩ hx₀⟩
  have := isOpenImmersion_toSpecΓ_of_isIndQuasiAffine X (W (a i₀)) (hW _)
  exact exists_iso_subsetLocallyRingedSpace S _ hS
    (Scheme.toΓSpec_base_injective_subset W hW E hE (a i₀)) hsurj
    (isOpenMap_codRestrict_of_comp_eq (hE (a i₀)) S _ hS hsurj
      (Scheme.Spec.map (X.stageToSubset W E hE ⟨a i₀⟩).op).continuous
      (W (a i₀)).toSpecΓ.isOpenEmbedding (hcompat i₀))
    fun x ↦ isIso_stalkMap_identityToΓSpec_subset W hW hdir E hEq x

/-- Let `E` be the intersection of a nonempty family of quasi-compact opens of an ind-quasi-affine
scheme `X`. Then `E ⟶ Spec Γ(E, 𝒪_X)` is an isomorphism of locally ringed spaces to an intersection
of quasi-compact opens. -/
@[stacks 0API "the embedding"]
theorem exists_iInter_iso_iInter_in_specΓ
    {X : Scheme.{u}} [AlgebraicGeometry.IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens)
    (hU : ∀ i, IsCompact (U i : Set X)) :
    let E : Set X := ⋂ i, (U i : Set X)
    let Z := subsetLocallyRingedSpace X.toLocallyRingedSpace E
    let Y := Spec.toLocallyRingedSpace.obj (op (LocallyRingedSpace.Γ.obj (op Z)))
    ∃ (p : ∀ i, Y ⟶ Spec.toLocallyRingedSpace.obj (op Γ(X, U i)))
      (V : I → Opens Y),
      (∀ i, IsCompact (V i : Set Y)) ∧
      (∀ i, (V i : Set Y) = (p i).base ⁻¹' Set.range (U i).toSpecΓ.base) ∧
      (∀ i (x : E), (p i).base (Z.toΓSpec.base x) =
        (U i).toSpecΓ.base ⟨x.1, Set.mem_iInter.mp x.2 i⟩) ∧
      (∀ i (W : Set X), IsOpen W → W ⊆ E →
        (p i).base ⁻¹' ((U i).toSpecΓ.base ''
          {x : U i | (x : X) ∈ W}) =
        Z.toΓSpec.base '' {x : E | (x : X) ∈ W}) ∧
      (∀ i, p i = (Scheme.Spec.map (X.openToSubset (U i) E
        (Set.iInter_subset (fun k ↦ (U k : Set X)) i)).op).toLRSHom) ∧
      ∃ e : Z ≅ subsetLocallyRingedSpace Y (⋂ i, (V i : Set Y)),
          e.hom.toHom ≫ ofSubset Y (⋂ i, (V i : Set Y)) =
            (identityToΓSpec.app Z).toHom := by
  intro E Z Y
  let J : Type u := compactOpenNeighborhoods E
  let W : J → X.Opens := fun j ↦ j.1
  have hJ : Nonempty J := compactOpenNeighborhoods_nonempty U hU E rfl
  have hdir : ∀ i j : J, ∃ k : J, (W k : Set X) ⊆ W i ∩ W j := compactOpenNeighborhoods_directed E
  have hEq : E = ⋂ j : J, (W j : Set X) := compactOpenNeighborhoods_iInter U hU E rfl
  have hW (j : J) : IsCompact (W j : Set X) := j.2.1
  have hE (j : J) : E ⊆ W j := j.2.2
  have hup (i j : J) : ∃ k : J, W i ≤ W k ∧ W j ≤ W k :=
    ⟨⟨W i ⊔ W j, (hW i).union (hW j), fun _ hx ↦ Or.inl (hE i hx)⟩, le_sup_left, le_sup_right⟩
  let a (i : I) : J := ⟨U i, hU i, Set.iInter_subset (fun k ↦ (U k : Set X)) i⟩
  let f (i : I) := X.openToSubset (U i) E (Set.iInter_subset (fun k ↦ (U k : Set X)) i)
  have hV (i : I) := isCompact_isOpen_preimage_range_toSpecΓ (U i) (hU i) (f i)
  exact ⟨fun i ↦ (Scheme.Spec.map (f i).op).toLRSHom, fun i ↦ ⟨_, (hV i).2⟩, fun i ↦ (hV i).1,
    fun i ↦ rfl, fun i x ↦ Scheme.spec_stageToSubset_base_toΓSpec W E hE ⟨a i⟩ x,
    fun i O _ hO ↦ Scheme.preimage_spec_stageToSubset_base_image_toSpecΓ W hW hdir E hEq hE hup
      (a i) hO, fun i ↦ rfl,
    exists_iso_iInter_preimage_range W hW hdir E hEq hE hup a subset_rfl⟩

/-- Let `E` be the intersection of a nonempty family of quasi-compact opens of an ind-quasi-affine
scheme `X`. Then `E ⟶ Spec Γ(E, 𝒪_X)` maps the opens of `X` in `E` to opens. -/
@[stacks 0API "opens"]
theorem isOpen_image_toΓSpec_of_isOpen
    (X : Scheme.{u}) [AlgebraicGeometry.IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens)
    (hU : ∀ i, IsCompact (U i : Set X))
    (E W : Set X) (hE : E = ⋂ i, (U i : Set X))
    (hWE : W ⊆ E) (hW : IsOpen W) :
    IsOpen
      ((subsetLocallyRingedSpace
          X.toLocallyRingedSpace E).toΓSpec.base ''
        { x : E | (x : X) ∈ W }) := by
  subst E
  obtain ⟨p, _, _, _, _, hWpre, _, _⟩ :=
    exists_iInter_iso_iInter_in_specΓ (X := X) U hU
  let i : I := Classical.choice ‹Nonempty I›
  rw [← hWpre i W hW hWE]
  let := isOpenImmersion_toSpecΓ_of_isIndQuasiAffine X (U i) (hU i)
  exact ((U i).toSpecΓ.isOpenEmbedding.isOpenMap _
    (hW.preimage (U i).ι.continuous)).preimage ((p i).1.1).hom.continuous

end AlgebraicGeometry
