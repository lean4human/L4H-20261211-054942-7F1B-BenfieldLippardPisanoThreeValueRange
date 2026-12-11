-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Arith.PisanoOrderRangeRefutation

open D5.S1.Recurrence.LucasEvenDescent
open D5.S1.Recurrence.LucasCompanion
open D5.S3.Arith.PisanoOrderRangeRefutation

private theorem fib_eq_lucas {m : ℕ} (a b : ℤ) (q : (ZMod m)ˣ)
    (hq : (q : ZMod m) = -(b : ZMod m)) :
    ∀ n : ℕ, (pisanoFib a b n : ZMod m) = lucasU (a : ZMod m) q (n : ℤ)
  | 0 => by simpa [pisanoFib] using (lucas_recurrence (a : ZMod m) q).1.symm
  | 1 => by simpa [pisanoFib] using (lucas_recurrence (a : ZMod m) q).2.1.symm
  | n + 2 => by
      rw [pisanoFib, Int.cast_add, Int.cast_mul, Int.cast_mul,
        fib_eq_lucas a b q hq (n + 1), fib_eq_lucas a b q hq n]
      push_cast
      rw [(lucas_recurrence (a : ZMod m) q).2.2, hq, neg_mul, sub_neg_eq_add]

private theorem count_multiples (e r : ℕ) (he : 0 < e) :
    ((Finset.Ico 0 (e * r)).filter (fun n => e ∣ n)).card = r := by
  have hmono : StrictMono (fun k : ℕ => e * k) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left h he
  calc
    ((Finset.Ico 0 (e * r)).filter (fun n => e ∣ n)).card =
        (Finset.range r).card := by
      symm
      apply Finset.card_bij (fun k _ => e * k)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and]
        exact ⟨hmono (Finset.mem_range.mp hk), ⟨k, rfl⟩⟩
      · intro i hi j hj hij
        exact hmono.injective hij
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and] at hn
        obtain ⟨k, rfl⟩ := hn.2
        have hkr : k < r := by
          by_contra! h
          exact (not_lt_of_ge (Nat.mul_le_mul_left e h)) hn.1
        exact ⟨k, Finset.mem_range.mpr hkr, rfl⟩
    _ = r := Finset.card_range r

/-- For unit second parameter, the full eventual-cycle definition counts exactly
the zeros used in the frozen refutation. -/
private theorem printed_claim_implies_restricted :
    wishpool_target_prop → D5.S3.Arith.PisanoOrderRangeRefutation.claim := by
  intro htarget a b m q hm hb1 hbneg hab hq
  letI : NeZero m := ⟨by omega⟩
  let p : ZMod m := (a : ZMod m)
  let d : ℕ := matrixPeriod p q
  let e : ℕ := entryPoint p q
  have hdpos : 0 < d := matrixPeriod_zmod_pos m (by omega) p q
  have hepos : 0 < e := (entry_point_spec p q).1
  have hdOne : companion p q ^ d = 1 := pow_orderOf_eq_one _
  have hdZ : companion p q ^ (d : ℤ) = 1 := by
    simpa only [zpow_natCast] using hdOne
  have ht : pisanoTailPeriod a b m 0 d := by
    intro n hn
    simp only [fib_eq_lucas a b q hq]
    change lucasU p q ((n + d : ℕ) : ℤ) = lucasU p q (n : ℤ)
    simp only [lucasU, Nat.cast_add, zpow_add, hdZ, mul_one]
  have hleast : pisanoLeastEventualPeriod a b m d := by
    refine ⟨hdpos, ⟨0, ht⟩, ?_⟩
    intro k hk hkperiod
    obtain ⟨s, htail⟩ := hkperiod
    have h0 : lucasU p q ((s : ℤ) + (k : ℤ)) = lucasU p q (s : ℤ) := by
      simpa only [fib_eq_lucas a b q hq, Nat.cast_add] using htail s le_rfl
    have h1 : lucasU p q ((s : ℤ) + (k : ℤ) + 1) =
        lucasU p q ((s : ℤ) + 1) := by
      have h := htail (s + 1) (by omega)
      simpa only [fib_eq_lucas a b q hq, Nat.cast_add, Nat.cast_one,
        add_right_comm] using h
    have hs := companion_power_shape p q (s : ℤ)
    have hsk := companion_power_shape p q ((s : ℤ) + (k : ℤ))
    change (↑(companion p q ^ (s : ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod m)) = _ at hs
    change (↑(companion p q ^ ((s : ℤ) + (k : ℤ))) :
      Matrix (Fin 2) (Fin 2) (ZMod m)) = _ at hsk
    have hpows : companion p q ^ ((s : ℤ) + (k : ℤ)) =
        companion p q ^ (s : ℤ) := by
      apply Units.ext
      rw [hsk, hs, h0, h1]
    have hmul : companion p q ^ (s : ℤ) * companion p q ^ (k : ℤ) =
        companion p q ^ (s : ℤ) * 1 := by
      simpa only [zpow_add, mul_one] using hpows
    have hkOne : companion p q ^ (k : ℤ) = 1 := mul_left_cancel hmul
    have hdvd : (d : ℤ) ∣ (k : ℤ) :=
      (companion_zpow_eq_one_iff p q (k : ℤ)).mp hkOne
    exact Nat.le_of_dvd hk (by exact_mod_cast hdvd)
  have hzero_iff (n : ℕ) : (pisanoFib a b n : ZMod m) = 0 ↔ e ∣ n := by
    rw [fib_eq_lucas a b q hq, lucas_eq_zero_iff_entry_dvd]
    exact Int.natCast_dvd_natCast
  have hdiv : e ∣ d := (hzero_iff d).mp (by
    simpa [pisanoFib] using ht 0 (by omega))
  have hde : e * (d / e) = d := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have hcount : pisanoZeroCount a b m 0 d = d / e := by
    unfold pisanoZeroCount
    rw [zero_add]
    have hfilter : ((Finset.Ico 0 d).filter
        (fun n => (pisanoFib a b n : ZMod m) = 0)) =
        ((Finset.Ico 0 d).filter (fun n => e ∣ n)) := by
      ext n
      simp only [Finset.mem_filter, hzero_iff]
    rw [hfilter]
    calc
      ((Finset.Ico 0 d).filter (fun n => e ∣ n)).card =
          ((Finset.Ico 0 (e * (d / e))).filter (fun n => e ∣ n)).card :=
        congrArg (fun t : ℕ => ((Finset.Ico 0 t).filter (fun n => e ∣ n)).card) hde.symm
      _ = d / e := count_multiples e (d / e) hepos
  have hset := htarget a b hb1 hbneg hab
  have hmem : pisanoZeroCount a b m 0 d ∈ ({0, 1, 2} : Set ℕ) := by
    rw [← hset]
    exact ⟨m, 0, d, hm, hleast, ht, rfl⟩
  change d / e ∈ ({0, 1, 2} : Set ℕ)
  rw [← hcount]
  exact hmem

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => D5.S3.Arith.PisanoOrderRangeRefutation.result (printed_claim_implies_restricted h)
