import ConcreteDigits
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets JetDigits
namespace ConcreteJets

private theorem left_product {R α : Type*} [CommRing R] (L : List α) (f : α → R) (b : R)
    (h : ∀ a ∈ L, IsCoprime (f a) b) : IsCoprime (L.map f).prod b := by
  induction L with
  | nil => exact isCoprime_one_left
  | cons a L ih =>
    exact (h a (by simp)).mul_left (ih (fun c hc => h c (List.mem_cons_of_mem a hc)))

private theorem combine {R : Type*} [CommRing R] (a b x t : R)
    (cop : IsCoprime a b) (ha : x ∈ Ideal.span ({a,t} : Set R))
    (hb : x ∈ Ideal.span ({b,t} : Set R)) :
    x ∈ Ideal.span ({a*b,t} : Set R) := by
  obtain ⟨u,v,h⟩ := cop
  obtain ⟨c,y,hy,hc⟩ := Ideal.mem_span_insert.mp ha
  obtain ⟨d,z,hz,hd⟩ := Ideal.mem_span_insert.mp hb
  obtain ⟨i,hi⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨j,hj⟩ := Ideal.mem_span_singleton.mp hz
  refine Ideal.mem_span_insert.mpr ⟨u*d + v*c, t * (u*a*j + v*b*i),
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
  calc
    _ = u*a*x + v*b*x := by rw [← add_mul, h, one_mul]
    _ = _ := by
      rw [show u*a*x = u*a*(d*b+z) by rw [← hd],
        show v*b*x = v*b*(c*a+y) by rw [← hc], hi, hj]
      ring

private theorem combine_list {R α : Type*} [CommRing R] (L : List α) (f : α → R) (x t : R)
    (cop : L.Pairwise (fun a b => IsCoprime (f a) (f b)))
    (h : ∀ a ∈ L, x ∈ Ideal.span ({f a,t} : Set R)) :
    x ∈ Ideal.span ({(L.map f).prod,t} : Set R) := by
  induction L with
  | nil => simp [Ideal.span_insert, Ideal.span_singleton_one]
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp cop
    exact combine _ _ _ _ (left_product L f (f a) (fun b hb => (ha b hb).symm)).symm
      (h a (by simp)) (ih hL (fun b hb => h b (List.mem_cons_of_mem _ hb)))

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "P" => model p K
local notation "B" => Fontaine.Branch p K

/-- A unit cross-evaluation supplies a Bézout identity by lifting its inverse. -/
theorem unit_contact {i j : OAI.NumberTheory.Beal.Jets.Slot p K}
    (h : ‖(P).ev i ((P).eta j)‖ = 1) : IsCoprime ((P).eta i) ((P).eta j) := by
  let b := (P).ev i ((P).eta j)
  have hb : ‖b‖ = 1 := h
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  let v := (P).teich i.1 b⁻¹
  have hv : (P).ev i v = b⁻¹ := (P).ev_teich i.1 i.2 _ (by rw [norm_inv, hb, inv_one])
  have hz : (P).ev i (1 - v * (P).eta j) = 0 := by
    rw [map_sub, map_one, map_mul, hv, inv_mul_cancel₀ hn, sub_self]
  obtain ⟨u,hu⟩ := ((P).ker i _).mp hz
  exact ⟨u,v,by rw [mul_comm u, ← hu, sub_add_cancel]⟩

abbrev Block (p : Nat.Primes) (K : Type) [Field K] :=
  List (ℕ × List (Fontaine.Branch p K × ℕ))

def apart (a b : Block p K) : Prop :=
  ∀ v ∈ a, ∀ w ∈ b, ∀ i ∈ v.2, ∀ j ∈ w.2, ‖(P).ev (v.1,i.1) ((P).eta (w.1,j.1))‖ = 1

theorem apart_coprime (a b : Block p K) (h : apart a b) :
    IsCoprime (kernelProduct (a.map group)) (kernelProduct (b.map group)) := by
  unfold kernelProduct
  apply left_product
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  apply IsCoprime.symm
  apply left_product
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  unfold ShiftGroup.kernelProduct
  apply IsCoprime.symm
  apply left_product
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  apply IsCoprime.symm
  apply left_product
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  exact (unit_contact (h v hv w hw i hi j hj)).symm.pow

/-- Take the maximum over blocks with zero cross-contact, instead of summing
orders from different coefficient components. -/
theorem component_precision (σ : B) (blocks : List (Block p K))
    (distinct : ∀ a ∈ blocks, ∀ v ∈ a, v.2.Pairwise (fun i j => i.1 ≠ j.1))
    (sep : blocks.Pairwise apart)
    {t : (P).R} (ht : (P).isTeich t) (nt : t ≠ 0) {l : ℕ}
    (hl : digitCountForComponents p.val ((P).w (0,σ) t)
      (blocks.map (fun a => a.map group)) ≤ l) :
    (p.val : (P).R) ^ l ∈ Ideal.span
      ({(blocks.map (fun a => kernelProduct (a.map group))).prod,t} : Set (P).R) := by
  refine combine_list blocks (fun a => kernelProduct (a.map group)) _ _
    (sep.imp (fun {a b} h => apart_coprime a b h)) ?_
  intro a ha
  exact sufficient σ a (distinct a ha) ht nt
    ((digitCount_le_digitCountForComponents _ _
      (List.mem_map_of_mem (f := fun a : Block p K => a.map group) ha)).trans hl)

end ConcreteJets
