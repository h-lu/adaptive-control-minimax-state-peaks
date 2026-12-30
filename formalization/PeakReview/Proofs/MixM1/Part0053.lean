module

public import PeakReview.Proofs.MixM1.Part0052

/-! Mixed root 1, leaves 1040621 through 1060333 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrlrlrrlrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e9936c8dba326db1ba10db26d91b3738836d61e16cd9c37360d9b0d7339c1b09d8ec2dce1b61b361b9c36c366c11d35b232d9b1d24ec66b670d874d7339c05b36366c399ce1b1b360872b731b193b4716e70db0d9b0db361b608d9cdcc32d9b1ad3840da6d1ba744d6c86e4da374e89ad9074e8b66cd86ccd9b04d96b6635b308d9b6361b37386d816cd8d9b0d9b361b1b3609b636c2d9b1b361b36366c10e9d16ccd9b0db19b3609b8b66cd86cd9b046cdcc6d839b66c0b66c6cd86cd9b0d9b360d9b04d6cc6b6616cd8d9b0dce1b1b36080
  decide +kernel

theorem part_rlrrllrlrlrrlrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_rlrrllrlrlrrlrrll part_rlrrllrlrlrrlrrlr

theorem part_rlrrllrlrlrrlrrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d731ae613763b08f370e70799ce1cce70136b9c3673826ec6d8479e1b83cce70d9ce023ce1d86cd8798ec366c1b36366c366c6cd81b366c399b360d9b1b361b36366c05ce366c39c7360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd809e70ec366c3ce1d86cd8366c6cd86cd8d9b0399b361ccd9b06cd8d9b0d9b1b3602e71cd8738e6c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_rlrrllrlrlrrlrrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e71b84db39c366e08df1c137326d9ce1cdc11b4dcc83b361d9b07361e71b360db05b36366c366c6cd82766c3738366c3b361e706cd82d9b1b361b36366c11ce370db1b1b360e71cd8738e706cd8d9b0d9b1b3602766c363a4b66c6cd84ecd86d9b06cd86d9c6cd8366c16cd8d9b0d9b1b3608ec71ce1b363366c6cd810
  decide +kernel

theorem part_rlrrllrlrlrrlrrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_rlrrllrlrlrrlrrrll part_rlrrllrlrlrrlrrrlr

theorem part_rlrrllrlrlrrlrrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b7137236bb18dd8c26ec7610dce89b646d76386eb04dd8ec20f31e616e70dce0d9b0dcd86e706cd8274ec2db19b361b636366c11d8ec366c3b1d1ccd9b0d9b3602d9b1b361b36366c1366cd86cdce1b05b36366c366c6cd821bb18f6382d9b361b9c1b361b359ac3738366c13b1d85b636366c36c6e1b3608f31d873366c361d6c366ccd9b016cd8d9b0d99b361b1b609ccdb361b0d9cd9b0dce02d9b1b361b36366c10369b46e7136c86d368dce89ad90738b66cd86cd9b04d96b635b08db31b6c616cd8d9b0d9b1b3609d8ec2d9b1b361b36366c10e745b366c366cd826cb5b1ad9846b66c35b6360b66c6cd86cd8d9b04ec7616cd8d9b0d9b1b36080
  decide +kernel

theorem part_rlrrllrlrlrrlrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_rlrrllrlrlrrlrrrl part_rlrrllrlrlrrlrrrr

theorem part_rlrrllrlrlrrlrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_rlrrllrlrlrrlrrl part_rlrrllrlrlrrlrrr

theorem part_rlrrllrlrlrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_rlrrllrlrlrrlrl part_rlrrllrlrlrrlrr

theorem part_rlrrllrlrlrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_rlrrllrlrlrrll part_rlrrllrlrlrrlr

theorem part_rlrrllrlrlrrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlrlrrrlrl : start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3636366c366c74c6cd8366b538ad9b191b361b36366c1b367857538e70c8e8d9b1d039c69ce39c1d9b16c8eb4cb69b1a80
  decide +kernel

theorem part_rlrrllrlrlrrrlrr : start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b356ce28d9b0d9b1b360d9ab9519b36383669b361b1b361b3366c3616cd8d9b0d9b09b36366c366cc6cd86cd8d9b06cd82d9b46cd86cd8d9b046cd8cb66c64d9b1b361b63616cd8d9b0d9b1d30874ab66c5366c6cd86c6cd86cd98d9b0d85b36366c36c6c2366cd8cb71cc7241cce63a63b1c730b99cc74d87638e61366c6cd875a3c3d18f19cc16cd8d9b0f46731ccd82399b19ccd8ec71cc1b38e4e671d38ea04d5d38e29ccec7a0ece8730e9d874e0bad1c768c738e61d6c3b0e704738e63399d1883b3968d4d9b1b0755b34874aea59a99ad2d69356b1748d60d6cc9d3a85d540
  decide +kernel

theorem part_rlrrllrlrlrrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_rlrrllrlrlrrrlrl part_rlrrllrlrlrrrlrr

theorem part_rlrrllrlrlrrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_rlrrllrlrlrrrll part_rlrrllrlrlrrrlr

theorem part_rlrrllrlrlrrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36cc8d9b0d9b1b360d9d2ad5b26c51b361b36366c0dae98dd09bb1d846d9936ce70d9d821b9936d8d88d9b9c6e10763b0d9b1b36366c0e9ad9c0b66c6cd86cd8d9b06cd86ce3666cd8361399b9c37381ccdcd86e701738d9b0d8d9b0e71b361ce366c1b3608ecc6c65b363926d9b0db360d9b0db3366c1b60b66c6cd86cd8d9b0d8d9b0439d15cb66363274cd7339c0e6e60b671b361ce366c1b361b398d9a6cd836c11b35b386c65b36367080d9b19b361b3638d986d373234d9b518e6c7386d8d8d9b05ad9c49b36a30366c6c6ce1b3636366c1b3732366d4366c6cd8366da2b66cd1b191b361b36366c06cd8d9366c6cd83666c9b336602
  decide +kernel

theorem part_rlrrllrlrlrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlrlrrrl part_rlrrllrlrlrrrr

theorem part_rlrrllrlrlrr : start.r.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_rlrrllrlrlrrl part_rlrrllrlrlrrr

theorem part_rlrrllrlrlr : start.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_rlrrllrlrlrl part_rlrrllrlrlrr

theorem part_rlrrllrlrl : start.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_rlrrllrlrll part_rlrrllrlrlr

theorem part_rlrrllrlrrl : start.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b38d9b1b26cd8d98d9b1b02eccd84d6cd8d917948db361b1b4e1b3636366c1b2b66c47493b363670d9b1b381e67387339c05d9b0ecd827366c6ce1b38d6c0f339c399ce02ecd8766c11b366c399ad8371b361b1b361ccd9b0d9b360d9b035b31ad986cd8d9b0d9b46cd80d9b1b61b361b36366c366c1b36366c366c6cd8366c6cd86cd8d9b00d9b61b86da36d606cd8d99b360d8d6cc6c35ce361b361b339b1ce0d9b01b36364d9b1b360d9b1b26cd8d9b008ec966c71d9b0ecd82eb384ecd366c1748d9b3636366c1acd9a1d9490
  decide +kernel

theorem part_rlrrllrlrrrl : start.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x766c3b360bb34d9b04ecd366c175a23cd8d8e6c1dc61d24ecd8766c175a32766c3b360bad1c46cd9b1b361b36366c0f1b873706cd8d9b0d9b1b36036676669b4c1ce39c371b83ab66036cd8d8d9b0738f0d9b1b361b36366c06b9c730f2d1d6808
  decide +kernel

theorem part_rlrrllrlrrrrl : start.r.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e719b38e703ccce660bb361d9b04ece39c366c7381e67387339c05d9b0ecd8235cc6b986e70db0d9b0dce1b61b360763b0d99b361b3366c06cd8d9b0e6c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3601aec635d8c37386d86cd86e70db8366c0ec761b8cd9b0db19b36039b1cd8738e6c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b004
  decide +kernel

theorem part_rlrrllrlrrrrr : start.r.l.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d9b1b361b36366c0ecd8d9c366c6ce02ecd8766c1356a6cd8d9b0d9b1b06d9b1b361b36366c05d9b0ecd823ce1d8738763b0eccd9b01b36366c36366c366c6cd86cd8d9b06cd81ccd9b0e67360d9b1b361b36366c07638e70d9b1b1b360d9b1b361b36366c1b36366c366c6cd8075b0ece0e4da6d874dcce700d99cd86cd366c1b1cb668e1ce370d9b1b360d9b0e71ce1b36366c1b36039b1b1b361b3639366c6cd804
  decide +kernel

theorem part_rlrrllrlrrrr : start.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_rlrrllrlrrrrl part_rlrrllrlrrrrr

theorem part_rlrrllrlrrr : start.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlrrrl part_rlrrllrlrrrr

theorem part_rlrrllrlrr : start.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlrrl part_rlrrllrlrrr

theorem part_rlrrllrlr : start.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrlrl part_rlrrllrlrr

theorem part_rlrrllrl : start.r.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l (by decide +kernel) part_rlrrllrll part_rlrrllrlr

theorem part_rlrrllrrlllll : start.r.l.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d3a36b4760e71d8e82d9b31b3661b36369b43669ad3681ad8d6c3666a6b366c04e9c74e1cce616cd9b0d9b360d69ad3686cd9b035b1ad986cd9b0d6cd0236b46d86d4e86d3a3a705b363674e86e613669b98d235a5b58e8d69c39c73826cd3a71ce1ae610d9a6b49ad3591b2e5ce1b44d5ad209d38e6399a2d69ad26cd9b06ad726935ad21b3535a8d6b26d410
  decide +kernel

theorem part_rlrrllrrllllrll : start.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad9a36b0dad1d0dac7474e0b5a9ad1ad9b0dad0b66cd86b6684eb1d16d9a3ac21ad363ac745b5a3b09ccba71072b94d6359b361ad9b06b4d4d6cd81ad9a36b0d6a6d04d9a6d68eb0db347583b1d1ce086cd8e99d3a1ae613669b9348d65d63a369c3a71ce09ad399ce1ad104
  decide +kernel

theorem part_rlrrllrrllllrlr : start.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a6c366cd8359ad4d86b66835b361ad686b5936a0ba745b5a3b09ccba711b366c366cd8366c6d361b36366c0d6cc6b661b34d9b0d66cd809cae9c4d6a359b361ad9b05b34d9b0d66cd826b668dad0b66cd86b66c106b668eb0b5b361b5a13b1d16d68e88d9b1bb1c4dca1b363729b41b94d8ec71acdb36078e359c1366c72ecd8760e5ce821b3636a6d0d9a6cd8366c72e70d73826cd37386e4413a745d63a2732e9c46cd369b0d69b360d9b1aeb1c37309ad366c0d66cd86b66c1ad35a4d66c821ae535a369b61b366c35b36073a35b346d604d69b1d8e8db347583a6763a08e674e1ae45acd9b0d9b360d9a6e4c9acd90d69ad9a1ad936a09b4d2d6cd1b5a1ad4da86d63a369c104
  decide +kernel

theorem part_rlrrllrrllllrl : start.r.l.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_rlrrllrrllllrll part_rlrrllrrllllrlr

theorem part_rlrrllrrllllrr : start.r.l.r.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b366c366cd835a6b4da1b366c0d6c6b661ad9b0d6b40b69b1ad3686d3635a6d06b64d68e5b636c26b9c435a9ad1b2d6c6b6135d3a206ccda6c366c6d360d69b46b64d686b4d8d6c9ad0135b361b5a1ad9a36b41b58e8dac7416d368d69ad0d69b1ad35a0d69ad1b8b6cc7584d974e886b4d8e9974e89ae640d9b1b4da1b34d69b41b3635cc9ad0d9a6b4d6808
  decide +kernel

theorem part_rlrrllrrllllr : start.r.l.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_rlrrllrrllllrl part_rlrrllrrllllrr

theorem part_rlrrllrrllll : start.r.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_rlrrllrrlllll part_rlrrllrrllllr

theorem part_rlrrllrrlllr : start.r.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68e9c5d389cae64359ac6ad4d6835a74e2e53951ad56a0d69ac6b49acd8d69ad06b5a4dab40
  decide +kernel

theorem part_rlrrllrrlll : start.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_rlrrllrrllll part_rlrrllrrlllr

theorem part_rlrrllrrllrll : start.r.l.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b35b1ad8366d36835b1ad86cd369b0d9b1b4d81b636c3669b340d9ad8db06cda741ad8d6c366c6d361b36369b036c6d86cd9b0d9b3600b666cd86b366c1ad35cc9b0d69b3606cd9b0d6cd0d66b26b641b4da37386d84da6d1ba7436c23a746b35b341b359b05ad6366cc366cd34359ac6cd8274e8d6b46d60dc7382d9b31b3661b36364d9b1b21acd6c369b50435b1ad85b70db0e746cd86d0dc9a74e8d9ac39c6cd8086cd9b0d6b435b346b5a0d6b46d86b5a36b035a9b46e9d0db09ad3635d3a26b9c41d33a7435cc2d9b361b366c1b34d935a6a1ad8d6c36a6b4135ca6c6b668dad0d66a6b436c746b4d821b363719366c6d8d235a5d3a369b0e71b3826b2e9c73872e70404
  decide +kernel

theorem part_rlrrllrrllrlrllll : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrllrlrlllrl : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ba744d7388e746cd9b0d9b3606cd6c6b604d974e89ae6474e8d9b361b366c0d9ad98d6cc08d6cd1b5a1acd4d6cd06d8e8d69b05b36366c366c6cd8365b670db3826cd8dce1b9c10d9b1a9b34d46cb7386e704d5b9c3738209d8e8dad1d83a71ce0b66c6cd86cd366c1b3637386e704d9b1b98f221ad35366cd835e63a26b6410
  decide +kernel

theorem part_rlrrllrrllrlrlllrrl : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd366c35a6cd8366c6ec7137286cd3729b0359b361ad9b06cd364d66cd80b66c6e9c4dcc86cd8dd389b9906adb361e704d766c3b08f3879c1b363366c61ec3d0d9b19b36304de63b09bb1c479c3cc366c66cd9b03d87a1b363366086cd8db26d0d9b1b64da0dd8e86e705d8e8e719b30e71b36609ba713728ec746ccd61ce3666c104d66cd86b66c16b4da9b0d66cd826b668dac2d6cd86b5a11b363763b09ba710d9b1ba713728376389ba711e70ec39c66cd9b03b61e1b336609b94d8ec71ad9b0db360738d6766c04366c6e64da86cd8da9b06e5363b1c6b361ce359c1366c72e760d738208
  decide +kernel

theorem part_rlrrllrrllrlrlllrrr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x74e8b66cd86cd9b04d96b635b08d6cc6b661b36366c366c6cd81b636c366c6cd86cd8d9b013a745ad9b0d6cd09b8b6b1d846cd9b0d9b360d9b1b361b36366c0d6c6b61b36366c366c6cd808
  decide +kernel

theorem part_rlrrllrrllrlrlllrr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_rlrrllrrllrlrlllrrl part_rlrrllrrllrlrlllrrr

theorem part_rlrrllrrllrlrlllr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.r (by decide +kernel) part_rlrrllrrllrlrlllrl part_rlrrllrrllrlrlllrr

theorem part_rlrrllrrllrlrlll : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.l (by decide +kernel) part_rlrrllrrllrlrllll part_rlrrllrrllrlrlllr

theorem part_rlrrllrrllrlrllr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36365d3a26b990d9a6b94d683669d63a36b4760e9c73a09ad39974e26ae503669ad35a1acda6c1ad35c9a4d66b482
  decide +kernel

theorem part_rlrrllrrllrlrll : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_rlrrllrrllrlrlll part_rlrrllrrllrlrllr

theorem part_rlrrllrrllrlrlrll : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrllrlrlrlrl : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b9d0db0b66b6635b306cd9b604d74e89ad91ce366cc6cd98366b635b02366cc6cd986cd8d4d9b1b21ad8d6c3669a6b4d416cd8d366c6cd8356c9b2e710d999b3346b64d5b209b36635b360d9a6c9ad366c0d6c6d86b3535a0b66c6cd86cd8d9b0738b6c6d84da9b1b9c373821b334d99b360d978e26cb6c6d8410
  decide +kernel

theorem part_rlrrllrrllrlrlrlrr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb5b31ad984e5b636c235b1ad86cd8d9b0d9b1b36074e8d9b361acd9b0139c5b366366cc26cb5b1ad846b635b0d9b1b361b36366c0e9d1b3366c3666cd808d9b1b361b36366c1b3636c9b4366c6dc4db206ccd9b0d99b360d9b1b26cd8e7105b36366c366c6d36836c9b46e70dce09b7136c8dcec1b9c10d9b1a9b36366c1b2db1b6139c5b9c3738209b36366c366c6cd8366c6ec761374e886cd8dd8e26e503666cd86b366c1b363b1d1366c6e53602d9b1b64da1b3636c9b41aec761374ec2371acd9b3606e359b304d6e70f3826ec7611d3a366cd8738d9b039c6cce71821b36369b0d9b1b4d836e1b705b39b0e73609bb1d84dd388d9acd986cd66b0410
  decide +kernel

theorem part_rlrrllrrllrlrlrlr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_rlrrllrrllrlrlrlrl part_rlrrllrrllrlrlrlrr

theorem part_rlrrllrrllrlrlrl : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrrllrlrlrll part_rlrrllrrllrlrlrlr

theorem part_rlrrllrrllrlrlrr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b5368d74e89adc435a6c6ba744d73883a7174e26ae51b366c366cd83669b26b4d9b035b1ad86b364d6a09ad4d8d6cd1b5a1ad9b0d6cd06d8e8d69d604369b1b6326cd8d6c9b41ad2e9d1ad361ce36704d9a74e39d0e5ce082
  decide +kernel

theorem part_rlrrllrrllrlrlr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_rlrrllrrllrlrlrl part_rlrrllrrllrlrlrr

theorem part_rlrrllrrllrlrl : start.r.l.r.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_rlrrllrrllrlrll part_rlrrllrrllrlrlr

theorem part_rlrrllrrllrlrr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b58d6cc366c6d3686cd8da6d036c6b61b366c366cd80b66c6d3686cd8da6d06b4da35b26b435a6d1adc4d6c81b366c366cd8369b1b26d3635a6d01366cc6cd986cd8da6d0d9a6b4da06b635b0d99b361acd9b016cd8da6d0d9b1b4da0d69ad1ae744d6c86b935a35d3a26b640d9b361b3366c1b4da35a6b4369b46b4d6808
  decide +kernel

theorem part_rlrrllrrllrlr : start.r.l.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrrllrlrl part_rlrrllrrllrlrr

theorem part_rlrrllrrllrl : start.r.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_rlrrllrrllrll part_rlrrllrrllrlr

theorem part_rlrrllrrllrr : start.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cb9935a8e9d1b358d6b0738d6c6d8135a6b46d3b0b6b476139c5d3a20e656a6cd9b0d6b435b346d6835ad1b586d4e826ad4dac745d3a274e2e9c40d69ad1b3a74373826b4d68d731b446ad4db1d1d3874e39c135a73393520
  decide +kernel

theorem part_rlrrllrrllr : start.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_rlrrllrrllrl part_rlrrllrrllrr

theorem part_rlrrllrrll : start.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_rlrrllrrlll part_rlrrllrrllr

theorem part_rlrrllrrlr : start.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a3535a6b46b4d6835a6b46d8d89ad35a35b26b9035a6d1a6b4da346b4d68d935a6b46c8365e70ec26cbce1d846e70db0b66b635b06ce9b4139d3a1b9c1738d6cc6b660d9b636c086cba71365ce2366d8db06cdb1b60435a6b46b4d686b4d68d69ad06b4d68d7389ad435a6b46ad4d681ad368d35a6b46b4da0d69ad1ac9ad35a35a6b406cbce1d84d9763b08d9b4db06e74174e8d9b361b366c0dc6b635b026cd6c6d8366d3a0b6c761b369b0d99b4d81ce35b31b36604365ce26cbb1c46d8d8b74e86e704db86d16cda6d0dce080
  decide +kernel

theorem part_rlrrllrrl : start.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrrllrrll part_rlrrllrrlr

theorem part_rlrrllrrrllllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b34e65d389ad4359ad35a0b5a74cba71357286b59a1359ad361ad9a16b59a36b423a65b6326d9a3a2d6cd86d846cd9b1a96cd8d9b086cd5a8d9b506d8cb5b1935b361d16b66c36c2366c726ccd984d9ab94748763a2eb1d139974e2366c6cd86d36c1b36366c366c6cd81acd9b0d6cd83669b361acd9b01395d326b51ad8e2d9b1d135b361b5a16b66c36cd0836b47616d68eb09d38ba9d11b36366c35b1b0d9b19b3630d9b1b361ad366c1b36335a609d32e9935728d6c71ad8db06cce8d99ac104
  decide +kernel

theorem part_rlrrllrrrlllllrll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlllllrlrll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd36a6d0d66cd82d9b1cae99357286b4d9b04d66cd86b66c16b4d9b0d6cd8236a6e991b395b63b086cd8d9b506aec53c65ad9b0ec239b19b3391366e5186e5368ec716cd9b0db3609ccb6cd8766c10d9b1abb1c4d7670ec20e996d9a3ad09caeb1d11b366c3b0d9b19b30e6cd86d6c1b3633669826ba64dca3b19d8ec1b338d99ac104d6cd86b6685acd9b0d6cd826d9a3ac2d6cd1b5a11b36366c366c6cd8366c66cd8d9b0366c6d4d76321b36366c1b363a66ce1366c6a08
  decide +kernel

theorem part_rlrrllrrrlllllrlrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b366c35b360b669b361acd9b04d6cc7585ad9b0d6cd08d9b1b361b36366c1b4d8de29af38784366c6cdca06cd8d9b0d9b1b360d9b1bb1d84dd3886cd8dd8c9b990136cd1d616b66c36cd09d8e8b6b47611b36366c366c6cd82d9b1b361b36366c1366c6cd86cd366c16cd8da9b94366c6cd820
  decide +kernel

theorem part_rlrrllrrrlllllrlrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_rlrrllrrrlllllrlrll part_rlrrllrrrlllllrlrlr

theorem part_rlrrllrrrlllllrlrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13669b361ad366c16cd8d9b43669b3608d9b1b361b3616cd8d9b0db1b09b36366c366c6cd82d9b46cd86cd8d9b043669b361b616cd8d9b0d9b09acd9b0d6cd82d69b361b366c11b3632d9b19366c6cd86cd8d85b36366c366c6c20d9b1b361b36366c16cd8d9b0d9b1b3609b36366d4366c6cd82d9b1b357286cd8d9b046cd8db0d9b0d9b19b360d9b1b361b36366c1b363366c609b3636c35b0b66c6cd86cd84d69b361acd9b05b34d9b0d69b3608d9b19b36366c1b36393666cc10
  decide +kernel

theorem part_rlrrllrrrlllllrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_rlrrllrrrlllllrlrl part_rlrrllrrrlllllrlrr

theorem part_rlrrllrrrlllllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_rlrrllrrrlllllrll part_rlrrllrrrlllllrlr
