/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BilinearSourceNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BilinearNaturality

/-!
# Naturality of bilinear pairings in the source

## Main definitions

* `CategoryTheory.Functor.natIsoOfHomEquiv`: the isomorphism of functors of a natural bijection
  between the morphisms out of their values.
* `DCAG.SheafOfModules.bilinearEquivTensorSheafHom`: bilinear pairings are morphisms out of the
  tensor product sheaf.

## Main results

* `DCAG.SheafOfModules.bilinearEquivTensorSheafHom_precomp`,
  `DCAG.SheafOfModules.inverseImageBilinearEquiv_precomp`: the bijections for tensor products and
  for inverse images are natural in both sources.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

/-! ## Functors compared by a family of hom-set bijections -/

namespace CategoryTheory.Functor

universe v₂ u₂ v₁ u₁

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {Φ Ψ : A ⥤ B}
  (e : ∀ (a : A) (N : B), (Φ.obj a ⟶ N) ≃ (Ψ.obj a ⟶ N))

/-- The natural transformation `Ψ ⟶ Φ` determined by a family of hom-set bijections natural in
the target and in the source: its component at `a` is the image of the identity of `Φ.obj a`. -/
def natTransOfHomEquiv
    (hN : ∀ (a : A) {N N' : B} (k : N ⟶ N') (g : Φ.obj a ⟶ N), e a N' (g ≫ k) = e a N g ≫ k)
    (hA : ∀ {a a' : A} (u : a ⟶ a') (N : B) (g : Φ.obj a' ⟶ N),
      e a N (Φ.map u ≫ g) = Ψ.map u ≫ e a' N g) :
    Ψ ⟶ Φ where
  app a := e a (Φ.obj a) (𝟙 (Φ.obj a))
  naturality a a' u := by
    have h₁ := hN a (Φ.map u) (𝟙 (Φ.obj a))
    have h₂ := hA u (Φ.obj a') (𝟙 (Φ.obj a'))
    rw [Category.id_comp] at h₁
    rw [Category.comp_id] at h₂
    exact h₂.symm.trans h₁

/-- Each component of `CategoryTheory.Functor.natTransOfHomEquiv` is an isomorphism: the
bijection at the target `Ψ.obj a` produces the inverse, and the naturality in the target alone
proves it is one. -/
lemma isIso_app_natTransOfHomEquiv
    (hN : ∀ (a : A) {N N' : B} (k : N ⟶ N') (g : Φ.obj a ⟶ N), e a N' (g ≫ k) = e a N g ≫ k)
    (hA : ∀ {a a' : A} (u : a ⟶ a') (N : B) (g : Φ.obj a' ⟶ N),
      e a N (Φ.map u ≫ g) = Ψ.map u ≫ e a' N g) (a : A) :
    IsIso ((natTransOfHomEquiv e hN hA).app a) := by
  refine ⟨(e a (Ψ.obj a)).symm (𝟙 (Ψ.obj a)), ?_, ?_⟩
  · have h := hN a ((e a (Ψ.obj a)).symm (𝟙 (Ψ.obj a))) (𝟙 (Φ.obj a))
    rw [Category.id_comp, Equiv.apply_symm_apply] at h
    exact h.symm
  · refine (e a (Φ.obj a)).injective ?_
    have h := hN a (e a (Φ.obj a) (𝟙 (Φ.obj a))) ((e a (Ψ.obj a)).symm (𝟙 (Ψ.obj a)))
    rw [Equiv.apply_symm_apply, Category.id_comp] at h
    exact h

/-- A family of hom-set bijections natural in the source and in the target is an isomorphism of
functors. -/
def natIsoOfHomEquiv
    (hN : ∀ (a : A) {N N' : B} (k : N ⟶ N') (g : Φ.obj a ⟶ N), e a N' (g ≫ k) = e a N g ≫ k)
    (hA : ∀ {a a' : A} (u : a ⟶ a') (N : B) (g : Φ.obj a' ⟶ N),
      e a N (Φ.map u ≫ g) = Ψ.map u ≫ e a' N g) :
    Ψ ≅ Φ :=
  @asIso _ _ _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ (natTransOfHomEquiv e hN hA)
    (isIso_app_natTransOfHomEquiv e hN hA))

end CategoryTheory.Functor

universe w v u

namespace DCAG.SheafOfModules

/-! ## Precomposition of a pairing with a product of morphisms -/

section Precomp

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {R : Sheaf J RingCat.{w}} {A A' B B' N : SheafOfModules.{w} R}

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The value on a pair of local sections of a pairing precomposed with a product of morphisms
of sheaves of modules: apply the two morphisms to the two sections first. -/
lemma pairingApp_prodMap_comp (q : moduleSheaf R A' ⨯ moduleSheaf R B' ⟶ moduleSheaf R N)
    (s : A ⟶ A') (t : B ⟶ B') (U : Cᵒᵖ)
    (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)) :
    pairingApp R (prod.map ((moduleSheafFunctor R).map s)
        ((moduleSheafFunctor R).map t) ≫ q) U a b =
      pairingApp R q U ((sectionsFunctor J U).map ((moduleSheafFunctor R).map s) a)
        ((sectionsFunctor J U).map ((moduleSheafFunctor R).map t) b) := by
  simp [pairingApp, Functor.map_prodMap_apply,
    Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]

/-- A bilinear pairing precomposed with a product of morphisms of sheaves of modules is bilinear,
because a morphism of sheaves of modules is additive and linear on sections. -/
lemma IsBilinearPairing.precomp
    {q : moduleSheaf R A' ⨯ moduleSheaf R B' ⟶ moduleSheaf R N}
    (hq : IsBilinearPairing R q) (s : A ⟶ A') (t : B ⟶ B') :
    IsBilinearPairing R (prod.map ((moduleSheafFunctor R).map s)
      ((moduleSheafFunctor R).map t) ≫ q) where
  add_left U a a' b := by
    rw [pairingApp_prodMap_comp, pairingApp_prodMap_comp, pairingApp_prodMap_comp,
      sectionsFunctor_map_moduleSheafFunctor_map_add, hq.add_left]
  add_right U a b b' := by
    rw [pairingApp_prodMap_comp, pairingApp_prodMap_comp, pairingApp_prodMap_comp,
      sectionsFunctor_map_moduleSheafFunctor_map_add, hq.add_right]
  smul_left U r a b := by
    rw [pairingApp_prodMap_comp, pairingApp_prodMap_comp,
      sectionsFunctor_map_moduleSheafFunctor_map_smul, hq.smul_left]
  smul_right U r a b := by
    rw [pairingApp_prodMap_comp, pairingApp_prodMap_comp,
      sectionsFunctor_map_moduleSheafFunctor_map_smul, hq.smul_right]

end Precomp

/-! ## Naturality in the source of the presheaf-level universal property -/

section PresheafTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O)}
  {A A' B B' N : SheafOfModules.{w} (commRingSheaf J O hO)}

/-- The universal property of the objectwise tensor product is natural in the two source modules. -/
lemma tensorHomOfPairing_precomp
    {q : moduleSheaf (commRingSheaf J O hO) A' ⨯ moduleSheaf (commRingSheaf J O hO) B' ⟶
      moduleSheaf (commRingSheaf J O hO) N}
    (hq : IsBilinearPairing (commRingSheaf J O hO) q) (s : A ⟶ A') (t : B ⟶ B') :
    tensorHomOfPairing (hq.precomp s t) = (_root_.PresheafOfModules.tensorHom s.val t.val) ≫
        tensorHomOfPairing hq := by
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  exact pairingApp_prodMap_comp q s t U a b

end PresheafTensor

/-! ## The tensor product sheaf over a presheaf of commutative rings -/

section TensorSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A : Cᵒᵖ ⥤ CommRingCat.{w}} {hA : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A)}
  {F F' G G' N N' : SheafOfModules.{w} (commRingSheaf J A hA)}

/-- Morphisms out of the tensor product sheaf of `F` and `G` are morphisms out of the tensor product
of the presheaves of modules `F` and `G`. -/
def tensorSheafHomEquivPresheafTensorHom :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G ⟶
        N) ≃
      (_root_.PresheafOfModules.tensorObj F.val G.val ⟶ N.val) :=
  (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).homEquiv
      (_root_.PresheafOfModules.tensorObj F.val G.val) N

/-- The tensor product sheaf represents bilinear pairings, for a presheaf of commutative rings whose
underlying presheaf of rings is a sheaf. -/
def bilinearEquivTensorSheafHom :
    { q : moduleSheaf (commRingSheaf J A hA) F ⨯ moduleSheaf (commRingSheaf J A hA) G ⟶
        moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q } ≃
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G ⟶
        N) :=
  (bilinearEquivPresheafTensorHom (hO := hA)).trans
    (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G) (N := N)).symm

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The inverse of `DCAG.SheafOfModules.tensorSheafHomEquivPresheafTensorHom` is natural in
the sheaf of values: this is the right-hand naturality of the sheafification adjunction. -/
lemma tensorSheafHomEquivPresheafTensorHom_symm_naturality
    (t : _root_.PresheafOfModules.tensorObj F.val G.val ⟶ N.val) (k : N ⟶ N') :
    (tensorSheafHomEquivPresheafTensorHom (hA := hA)).symm (t ≫ k.val) =
      (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G)).symm t ≫ k :=
  Adjunction.homEquiv_naturality_right_symm
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩) t k

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The inverse of `DCAG.SheafOfModules.tensorSheafHomEquivPresheafTensorHom` is natural in
the two source modules: this is the left-hand naturality of the sheafification adjunction. -/
lemma tensorSheafHomEquivPresheafTensorHom_symm_precomp
    (t : _root_.PresheafOfModules.tensorObj F'.val G'.val ⟶ N.val) (s : F ⟶ F') (u : G ⟶ G') :
    (tensorSheafHomEquivPresheafTensorHom (hA := hA)).symm
        ((_root_.PresheafOfModules.tensorHom s.val u.val) ≫ t) =
      (DCAG.SheafOfModules.Tensor.sheafification
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).map
          (_root_.PresheafOfModules.tensorHom s.val u.val) ≫
        (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F') (G := G') (N := N)).symm t :=
  Adjunction.homEquiv_naturality_left_symm
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩)
    (_root_.PresheafOfModules.tensorHom s.val u.val) t

/-- The universal property of the tensor product sheaf is natural in the sheaf of values. -/
lemma bilinearEquivTensorSheafHom_naturality
    (q : { q : moduleSheaf (commRingSheaf J A hA) F ⨯ moduleSheaf (commRingSheaf J A hA) G ⟶
        moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) (k : N ⟶ N') :
    bilinearEquivTensorSheafHom (hA := hA)
        ⟨q.1 ≫ (moduleSheafFunctor (commRingSheaf J A hA)).map k, q.2.comp k⟩ =
      bilinearEquivTensorSheafHom (hA := hA) q ≫ k :=
  (congrArg (fun t ↦ (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G) (N :=
      N')).symm t)
      (tensorHomOfPairing_comp (hO := hA) q.2 k)).trans
    (tensorSheafHomEquivPresheafTensorHom_symm_naturality (hA := hA) _ k)

/-- The universal property of the tensor product sheaf is natural in the two source modules. -/
lemma bilinearEquivTensorSheafHom_precomp
    (q : { q : moduleSheaf (commRingSheaf J A hA) F' ⨯ moduleSheaf (commRingSheaf J A hA) G' ⟶
        moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) (s : F ⟶ F') (u : G ⟶ G') :
    bilinearEquivTensorSheafHom (hA := hA)
        ⟨prod.map ((moduleSheafFunctor (commRingSheaf J A hA)).map s)
          ((moduleSheafFunctor (commRingSheaf J A hA)).map u) ≫ q.1, q.2.precomp s u⟩ =
      (DCAG.SheafOfModules.Tensor.sheafification
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).map
          (_root_.PresheafOfModules.tensorHom s.val u.val) ≫
        bilinearEquivTensorSheafHom (hA := hA) q :=
  (congrArg (fun t ↦ (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G) (N :=
      N)).symm t)
      (tensorHomOfPairing_precomp q.2 s u)).trans
    (tensorSheafHomEquivPresheafTensorHom_symm_precomp (hA := hA) _ s u)

/-- The inverse of `DCAG.SheafOfModules.bilinearEquivTensorSheafHom` is natural in the sheaf of
values: the bilinear pairing of a morphism composed with `k` is the original pairing composed with
`k`. -/
lemma bilinearEquivTensorSheafHom_symm_naturality
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G ⟶ N)
    (k : N ⟶ N') :
    (bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N')).symm (t ≫ k) =
      ⟨((bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm t).1 ≫
          (moduleSheafFunctor (commRingSheaf J A hA)).map k,
        ((bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm t).2.comp k⟩ := by
  refine (bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N')).symm_apply_eq.2 ?_
  simpa using (bilinearEquivTensorSheafHom_naturality (hA := hA)
    ((bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm t) k).symm

/-- The inverse of `DCAG.SheafOfModules.bilinearEquivTensorSheafHom` is natural in the two
source modules. -/
lemma bilinearEquivTensorSheafHom_symm_precomp
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F').obj G' ⟶
        N)
    (s : F ⟶ F') (u : G ⟶ G') :
    (bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm
        ((DCAG.SheafOfModules.Tensor.sheafification
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).map
          (_root_.PresheafOfModules.tensorHom s.val u.val) ≫ t) =
      ⟨prod.map ((moduleSheafFunctor (commRingSheaf J A hA)).map s)
            ((moduleSheafFunctor (commRingSheaf J A hA)).map u) ≫
          ((bilinearEquivTensorSheafHom (hA := hA) (F := F') (G := G') (N := N)).symm t).1,
        ((bilinearEquivTensorSheafHom (hA := hA) (F := F') (G := G') (N := N)).symm t).2.precomp s
            u⟩ := by
  refine (bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm_apply_eq.2 ?_
  have h := bilinearEquivTensorSheafHom_precomp (hA := hA)
    ((bilinearEquivTensorSheafHom (hA := hA) (F := F') (G := G') (N := N)).symm t) s u
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end TensorSheaf

/-! ## Naturality in the source of the inverse-image bijection -/

section InverseImage

universe w' v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'}) {F F' G G' : SheafOfModules.{w'} O}
  (N : SheafOfModules.{w} (inverseImageRingSheaf f O))

/-- The bijection between pairings of the inverse images of two sheaves of modules and pairings
into the direct image is natural in the two source modules. -/
lemma inverseImagePairingEquiv_precomp (u : F ⟶ F') (v : G ⟶ G')
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F') ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G') ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    inverseImagePairingEquiv f O F G N
        (prod.map ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
            ((inverseImageModules f O).map u))
          ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
            ((inverseImageModules f O).map v)) ≫ q) =
      prod.map ((moduleSheafFunctor O).map u) ((moduleSheafFunctor O).map v) ≫
        inverseImagePairingEquiv f O F' G' N q := by
  have key : prodComparison f.inverseImage (moduleSheaf O F) (moduleSheaf O G) ≫
        (prod.map ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
            ((inverseImageModules f O).map u))
          ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
            ((inverseImageModules f O).map v)) ≫ q) =
      f.inverseImage.map (prod.map ((moduleSheafFunctor O).map u)
          ((moduleSheafFunctor O).map v)) ≫
        (prodComparison f.inverseImage (moduleSheaf O F') (moduleSheaf O G') ≫ q) := by
    rw [moduleSheafFunctor_map_inverseImageModules_map,
      moduleSheafFunctor_map_inverseImageModules_map]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m ↦ m ≫ q)
          (prodComparison_natural f.inverseImage ((moduleSheafFunctor O).map u)
            ((moduleSheafFunctor O).map v)).symm).trans (Category.assoc _ _ _))
  exact (congrArg (fun m ↦ f.adj.homEquiv (moduleSheaf O F ⨯ moduleSheaf O G)
      (moduleSheaf (inverseImageRingSheaf f O) N) m) key).trans
    (f.adj.homEquiv_naturality_left _ _)

/-- The bilinear pairings of the inverse images are the bilinear pairings into the direct image,
naturally in the two source modules. -/
lemma inverseImageBilinearEquiv_precomp (u : F ⟶ F') (v : G ⟶ G')
    (q : { q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F') ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G') ⟶
          moduleSheaf (inverseImageRingSheaf f O) N //
      IsBilinearPairing (inverseImageRingSheaf f O) q }) :
    (inverseImageBilinearEquiv f O F G N
          ⟨prod.map ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
              ((inverseImageModules f O).map u))
            ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
              ((inverseImageModules f O).map v)) ≫ q.1,
            q.2.precomp _ _⟩).1 =
      prod.map ((moduleSheafFunctor O).map u) ((moduleSheafFunctor O).map v) ≫
        (inverseImageBilinearEquiv f O F' G' N q).1 :=
  inverseImagePairingEquiv_precomp f O N u v q.1

/-- The inverse of `DCAG.SheafOfModules.inverseImageBilinearEquiv` is natural in the sheaf of
values. -/
lemma inverseImageBilinearEquiv_symm_naturality
    {N N' : SheafOfModules.{w} (inverseImageRingSheaf f O)}
    (p : { p : moduleSheaf O F ⨯ moduleSheaf O G ⟶
        moduleSheaf O ((directImageModules f O).obj N) // IsBilinearPairing O p })
    (k : N ⟶ N') :
    (inverseImageBilinearEquiv f O F G N').symm
        ⟨p.1 ≫ (moduleSheafFunctor O).map ((directImageModules f O).map k),
          p.2.comp ((directImageModules f O).map k)⟩ =
      ⟨((inverseImageBilinearEquiv f O F G N).symm p).1 ≫
          (moduleSheafFunctor (inverseImageRingSheaf f O)).map k,
        ((inverseImageBilinearEquiv f O F G N).symm p).2.comp k⟩ := by
  refine (inverseImageBilinearEquiv f O F G N').symm_apply_eq.2 (Subtype.ext ?_)
  simpa using (inverseImageBilinearEquiv_naturality f O F G
    ((inverseImageBilinearEquiv f O F G N).symm p) k).symm

/-- The inverse of `DCAG.SheafOfModules.inverseImageBilinearEquiv` is natural in the two source
modules. -/
lemma inverseImageBilinearEquiv_symm_precomp {N : SheafOfModules.{w} (inverseImageRingSheaf f O)}
    (u : F ⟶ F') (v : G ⟶ G')
    (p : { p : moduleSheaf O F' ⨯ moduleSheaf O G' ⟶
        moduleSheaf O ((directImageModules f O).obj N) // IsBilinearPairing O p }) :
    (inverseImageBilinearEquiv f O F G N).symm
        ⟨prod.map ((moduleSheafFunctor O).map u) ((moduleSheafFunctor O).map v) ≫ p.1,
          p.2.precomp u v⟩ =
      ⟨prod.map ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
              ((inverseImageModules f O).map u))
            ((moduleSheafFunctor (inverseImageRingSheaf f O)).map
              ((inverseImageModules f O).map v)) ≫
          ((inverseImageBilinearEquiv f O F' G' N).symm p).1,
        ((inverseImageBilinearEquiv f O F' G' N).symm p).2.precomp _ _⟩ := by
  refine (inverseImageBilinearEquiv f O F G N).symm_apply_eq.2 (Subtype.ext ?_)
  simpa using (inverseImageBilinearEquiv_precomp f O N u v
    ((inverseImageBilinearEquiv f O F' G' N).symm p)).symm

end InverseImage

end DCAG.SheafOfModules

end
