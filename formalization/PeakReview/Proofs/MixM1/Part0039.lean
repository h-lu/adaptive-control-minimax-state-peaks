module

public import PeakReview.Proofs.MixM1.Part0038

/-! Mixed root 1, leaves 765435 through 785214 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb64e6c73874b478f0d0d9b19ce370dc6e0e59a0d96c9b8dc34e661ad8ce71ce1a8359b2d1acd99a1ab58d5ab40d6cc6cd9b06b5366c1b34da3661b35a39ad0e51b38d8d98d939c6c73636c3986cd8354d69a9ad4d9b061ad34db1ad83669b4d683666cc6cb90d9b1b26ca6b4d4d41b4d6c369ad0d39b46d8636678e361b366c1ab668d9b05ad35b0da6b608da6d86d3687368e6d06cce4e5a1b34d9e1b0d9b0d9b361b360d69b346b4d6c0da69b346cc81b34d366e1a9b2371b1ac9b3350d969ce33646ccd4e786c72c80db1ad1b4db41b365a366c366b1ad81b4d9a369b360d6c6c6b63a06cd8d98da6b4395ca6b46b638b51b35836669b361b34d8d680
  decide +kernel

theorem part_lrrrlllllrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d68dc68d9a6d26cd0d9a4d9a6cc6d36366d0db19d88e6c6d872d06cd8d6399b1cb40d999ac6b26b3669a365a6cd03666c6cd86cd8d31acd68d91b2ad546ad35689b4d35a3590d9a6cd8d1b34d6984
  decide +kernel

theorem part_lrrrlllllrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrl part_lrrrlllllrlrlrr

theorem part_lrrrlllllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrll part_lrrrlllllrlrlr

theorem part_lrrrlllllrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlllllrlrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x73398b669cda16cd369b42366c66cd88d9b16da3c39b1ce09ad8b99b873370435b361ad8d86cd8d59b0da1ad9b0d9b360d66cd87580dcf07b06d8d9b0da86b5636a361b39c399ce0d9ad1ad8da0d9b1b361ab50d5a9ab1b2b6947380
  decide +kernel

theorem part_lrrrlllllrlrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8d9b1cce71ce0371b635b8e02d69b38e706cd9b06cd9b0d9b04de386ec70763c366c6cd836e1d86d8d8db1b01d3cc399b3639b078e366c6cd805b8d8d9b0da6c6cd8366cd86b6c1ad8d8d66c0d9b1b360db1d873639b076c3b0d9b1ad81b366c08d6cd86ce66c1ad6c35b3605ad9b0d9b0d6cd86b60c763b0d9b1cd83a761b3634d9b1b0366c6c399ce39c1d8e371b1b3606cd9b02e6c7386c6cd366c361b3986cd8d9b1b361b0d9d306a0
  decide +kernel

theorem part_lrrrlllllrlrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b98ddb0ec0e71b86e361ad39b0da69b36036c6ec7073398db1d86cd8d9b00b66c6d368e6d0e6c7381b366c1b3639c738738e70366cd81a8d9ad9366cd81b721ad36689adcd8770366d9c37360366c6d86cd8d9b06cd8d9b01a6cd8d366c6c366c69b6360d9b1b26cd8d0e64d9b1b1b36361b36366c1b36366c366c6d8366c6c6cd8d81d38e702366c6c6c9ad39c730d9b066cd8d8d93673361b360d61ad8da6c35b28d92d9cc6c9a0
  decide +kernel

theorem part_lrrrlllllrlrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrrlrlll part_lrrrlllllrlrrrlrllr

theorem part_lrrrlllllrlrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e32dd1adb1d8366d36c06cde386ec7804e745b638db44e746b6c760dad808dc9e9c16b670dd0d937386ec7606cd8d826d2db61b1b24356e9b60ee09ccb66f1c3763c073a6e6047638ba6d86cd8ec71b06e366b604f4c7616ec70d74ec0d9b1b0db1b986cd8e9e1b020
  decide +kernel

theorem part_lrrrlllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrll part_lrrrlllllrlrrrlrlr

theorem part_lrrrlllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6adc784d96cda6e703736c08e65b8dc27743b0b6d1ad9b06d8d6cd810d6c9aec7846ad9399736c39b420e65ce26cdad0d9b60b69b61b4da186cb64d9b473616cda39b0d06cb64e6d1b617368e6c2365b2738e70b9c73840
  decide +kernel

theorem part_lrrrlllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrl part_lrrrlllllrlrrrlrr

theorem part_lrrrlllllrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrll part_lrrrlllllrlrrrlr

theorem part_lrrrlllllrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ec2d9a6e36c13a5b38d92365cc93997368e6d09d3c2ec761b3636c1ba35b1b39c6e011d8f0b9b1ce136ce16cd8d6c20e67361a9cce70d46b6352d6c69a1ab52738dc2e71b84d6cd86cd86da35b36066b66c35b0dad1ad83960d9c67389b4d8cd9b1a03a5b638db361b426b951ab6952738d9ce0db360d9c731ab50d367386cdc1b4d8da6c1b361a8da956cad4a8d956ab10dc6a6cda346cd8d4d9b184
  decide +kernel

theorem part_lrrrlllllrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrl part_lrrrlllllrlrrrr

theorem part_lrrrlllllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrl part_lrrrlllllrlrrr

theorem part_lrrrlllllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrl part_lrrrlllllrlrr

theorem part_lrrrlllllrl : start.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllrll part_lrrrlllllrlr

theorem part_lrrrlllllrrllll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d96c9acd9b05b3364d9a6c2369b1ad26cd8d6a6d06d36354d9b1ab505b36364d9b1a88d66cd86b66c1b36366c3666c16b66c3b360b59b1ad846cd8da6c366c6cd8366c6ad46cd8d6a0b66c6cd86cd8d9b06cd8d6366b04366c6cd86cd8d86cd8d8d9b05b334d99b0d9a6cd826d3634d9b1b4359a6b4da0b66a6cd446cd8d8d99b0d9b1b360b59b1ad86cd8d9b04d9b1b46d8da1acda366d05b356366b0d9ac6cd6082d6c9d9a16ad8d6c26b46ccd8d9b0d9b0b6a46b635b0d6c6b60ba744d9b1b3616ad484
  decide +kernel

theorem part_lrrrlllllrrlllr : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad4d68d6cd876686b3635b05d63a2ec7610d69b1d63a3b1d82d5d3a20d5d29ad1acd8d6c366c6cd82ec761ad8ec11ad34ec761ad8ec1763a3b1d820b666ad9346ad96d06add1ba168d6b4b504
  decide +kernel

theorem part_lrrrlllllrrlll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lrrrlllllrrllll part_lrrrlllllrrlllr

theorem part_lrrrlllllrrllr : start.l.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x74ea2ea766135a3666c96cd36493a65d63a26b51b36366c3666cd8366c6cd86cd8d9b02d6c96ad920e9d85ad3b09ad1b34d3668a763a2ec7613a65d28d9b1b1b361b36366c16b635b082d96b49ab544d9b1b1b3616cd8d8d9b09aab6546cad94a6ccd8d6366b0b656a4d95aa514
  decide +kernel

theorem part_lrrrlllllrrll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrlllllrrlll part_lrrrlllllrrllr

theorem part_lrrrlllllrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d8d5d326b4366c6b4d6835a6b4758e8bb361d984d5d321ad363574c9ad02d99ad361ab5a6c1b335a9b0d66b4d8135d8da1e616ccd9b0d9b3609ba2d6c9d9846d8e364e9d86cd82d9b1b26cd8d9b04e5b25b3364874cbb361d613574c8dc7361b3706cd8d9b0d9b1b3605b3670d7360b66c6cd86ccd9b041b34d9b0d66cd82d9b1b361b36366c135b26b6685b2d9359b3608d9b1b49b36369b06d3635a4d9b1ad4da05b36364d9b1b223b361d9b05acd9b0d6cd827668ec2ecd8766846cd8d9b0d9b1b360d9b1b4d86cd8d9b02d9b1b361b36366c1b36366c366c6cd8105ad35a35a3a5ad989ad0e9d174eb09ad1b4b668d6c66cd82d908
  decide +kernel

theorem part_lrrrlllllrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b535a3a5ad924d69ad1d3a2ecc766135a0d974e89ad1ab64b65b249ad4d68d6cd1d9b05b3366c366cd8274ba902d96b49b2d6913696cc5b3636366c26b472ad9526cd8d8d9b0b66c6c6cd84d56aa3656ca514
  decide +kernel

theorem part_lrrrlllllrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrl part_lrrrlllllrrlrr

theorem part_lrrrlllllrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllrrll part_lrrrlllllrrlr

theorem part_lrrrlllllrrrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrllrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad98d99b3435a9acd9839b47360b66c6cd86cd8d86cd366c366c6cd81ad4d5a35a6d04d5b31b61ad6361b3639b05b3634d9b1b0d69a6d3608da6b51b4d686e3c16b35a3669b360d6c6ccd9b0369b1b3609ad36369b0db1b82d99b346d9b06ad98d86d36366c10
  decide +kernel

theorem part_lrrrlllllrrrllrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd63616cd8d9b0d9b1b3609b36366c366c6c2d9b1b361b36366c10d9b1b361b363986cd8d9b0d9b1b3606cd8d9b0d9b1b0d9b1b361b05b3636359366c6cd86b4d6a0d9b1b26cd8d6c08d9b1ad86cd8d9b05ad8da366c6cd826cd366c366c6cd82d99ad86cd8d9b046b6368d9b1b360b69a6cd8d9b04d9b1ad86cd8d9b05ad36366c6cd821b36366c366c6cd8366c6cd86cd8d9b0366c6cd86d9b06cd366c360b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b410
  decide +kernel

theorem part_lrrrlllllrrrllrll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllllrrrllrlll part_lrrrlllllrrrllrllr

theorem part_lrrrlllllrrrllrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3366c366c6cd8359b346cd366c0d69ad986d35ac0b66c6cd86cd8d9b05b36366c366c6cd826ccd9b0d9b1b360b59b346cd366c10d9b361ad366c1ad9a366cd81ad4d8d69b05b36366c366c6cd8366c6cd86cd8d9b03669b361b66c1b3366c3608d69b36686b4d6b06cd68e6d05b34d9b0d9b1b360d99ad1b36366c0d6b1acd9a1ad35b3026d8d6b0da6d8369b1b360b66c6cd86cd8d9b06cd366c366c6cd81ad98d8d69b04366733478f0d8e6d1cda1cc16b36639c6c6d8dc3608
  decide +kernel

theorem part_lrrrlllllrrrllrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlllllrrrllrll part_lrrrlllllrrrllrlr

theorem part_lrrrlllllrrrllrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2d3ac5d235a6b4369a6cd8d9b05acd9b1b3609ad36366c6cd82d99b36366c11ad9b1ad82eb63684d99b36366c16b66c6b420d66b1b361d69b0bb3135b3635a1769b08ecc5d2769b0bac40ecc5d89da2f11d2d3a5a1ad8d99b360b5b1acd9a139b45b623669b36366c16b366c6b609ad356cc2d66b6441acd6366c359ad616b5a278b91d69b0bb344dad176880
  decide +kernel

theorem part_lrrrlllllrrrllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x75b1b42ecd135ad175a23b345d89da6c2ecc43666cd86cd8d9b05acda3669b3609ad35ac2da6b446b6368d9b1b360b69b1b36366c13666b46cd8d9b05ad8d99b36083a5a762e46b4e9686b4d66cd0b66b584e6d17362366cd8d6c175b1b426b35b30b5ad6103c5c9ac6b5a2ed135a1b8bc4d68da6b45b35a272d06b4d8f1726b0d997362dc4d680
  decide +kernel

theorem part_lrrrlllllrrrllrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlllllrrrllrrl part_lrrrlllllrrrllrrr

theorem part_lrrrlllllrrrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlllllrrrllrl part_lrrrlllllrrrllrr

theorem part_lrrrlllllrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllllrrrlll part_lrrrlllllrrrllr

theorem part_lrrrlllllrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9366c6cd86cd8d82d9a6c6c9b3366c366c1366c6c6c96cd8d92366c6c9b36345366c6cd86cd8d9b06cd8d9b0d9b3605ab66366c35ac6cd826cd8d9b0d9b1cc366c6cd86cd8d9b02d9b1b361b361b36366c366c11b36366c366c366c6cd86cd8366c6c6b6360cd9b1b26cd8d9b06cd8d366c6c10d9a6cd686e16b4d4d89b34ca7368db0d8b5a6b46d35a1b8f04e6c7361cc5acd369b0d9b820d9b1b1b26cd8d9b0d9b416cd8d9366c6cd826cd8d92d9b1b247336364d9b1a29b34d4d6c6cd835a6cda0b66c6c96b4d48d69a6b450
  decide +kernel

theorem part_lrrrlllllrrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab64b5b3635b04d96c96b66c6cd823a5d48d69d86c6c6c96cd8d8d924eb4d85d989d6c6d0bb4d11d4ba4ecc5d21d8e8d8d6c366c6c35b1b1b36366c0b66c6cd86cd8d86cd8d6c366c6cd813696c9acd9b1b05ad8cd9369a6cd820da5b25acd9b1b309ab4b66b44752ea46ccd8d92d9a49ad9b1ad0bad36135ad17688ecc5d627662eb10d99b346cd361ab58d99b3605b4d68d9ad09ad8cd9369a6cd82d69a9ad35b040
  decide +kernel

theorem part_lrrrlllllrrrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d6a2da6b44e5c8d66cc6ccd85ad63666cd82734b9b4435a6b45b4d6a272e46b4d4d69ad0b66e10e6d173626b46b4d6cc2d66b51371721b368b9b44d68d6a6b36616b4d6cc26e2dc40
  decide +kernel

theorem part_lrrrlllllrrrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8ec366c6d83b1d8763b0366c6cd82ec74763c1aec61b36366c13669e3c361b36366c16cce668d9b1b3608e9d1d8ec1b46cd8d85ba4d8d9b1b3609d8ec3635b0d9b1b0ba5b1b46cd8d9b04366c6cd366c361b363616cd8d9b0d9b1b3609b34d9b0d9b1b0b666cd86cd8d9b046cd366c3635a6cd0d9366c6cd86c6cd8d6c361b360b66c6c9b36366c10da6c6cd8d9b05acd9b1b3609ad8d99b342d69ab6611acd9b1b360b5ad8da13666cd8d9b05ad9b1ad821b36366c366c6cd82d9b1b361b36366c1356cc6ccd9b05ad63666cd08d9b1ad8ec361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlllllrrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrrrlrrrrl part_lrrrlllllrrrlrrrrr

theorem part_lrrrlllllrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrrrlrrrl part_lrrrlllllrrrlrrrr

theorem part_lrrrlllllrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrrrlrrl part_lrrrlllllrrrlrrr

theorem part_lrrrlllllrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrlrl part_lrrrlllllrrrlrr

theorem part_lrrrlllllrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllrrrll part_lrrrlllllrrrlr

theorem part_lrrrlllllrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3636c3635b1d86c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd823b19b1d3361b363616b635a366c6cd826cd8d9b0d9b1b0b66c6b61b36366c10d9b1b361b358da1b36366c366c6cd81b36366b0d69b346b3660d9b1b361ad35a35a6b405b3636369366c6cd86cd63682d9b1b1ae926cd8d9b0d763b09add104369b1b36366c16ccd9b1b3609ad8d68d9b1b360b69b1b36366c11b3366c6cd82d6cd8d6c1369b1b36366c16b366c6cd821b36366c366c6cd835b1ad86cd8d9b0366c6cd86cd8d9ac1b36366c366c6cd80b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9ad1b358366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlllllrrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce9b42db1378c6bb1c1b36366c174da35b1b3608e746d8db05b3a6d09b3b18d74e8366c6cd82da6d1b36366c10da6d86b63616e369b609b36366c366c6c2d9b1b361b36366c11b638d939d1b636c0b66c6c6c9b36366c366c6c10e5a6cdb1b60b73a11d8b9366b635b05da6d087370bc4db1b61b36366c173a36c6b608d9d3685b626b6366c366c6cd82db1b61ad8d9b040
  decide +kernel

theorem part_lrrrlllllrrrrlrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrrrrlrlll part_lrrrlllllrrrrlrllr

theorem part_lrrrlllllrrrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b635b0d9b1b360b6c6d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1d8e361b36366c16b635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd83669b361b36366c05b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3602371b635b05b369b426b4d9b0d9b1b360b66d86b4d9b046d36c366c6cd82dc6d8d6c1366c6cd86cd8d9b05ad8da366c6cd821b36c359b360db46cd6c0d9b361b366c1ad68d9b3602d6c6b61b36366c1b636c366c6cd81b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlllllrrrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x762d366d8db05ce9b4236e1789d368d6c6cd82d9b636c10d9d3685b626d8d6c366c6cd82da6d1ad8d9b0473a36c6d82d9ce84d9b1b361b36366c16d8d6c366c6cd820d69d8b91ad373a17621b366d8db06e740bb169ce8db1ad82d9b4db040
  decide +kernel

theorem part_lrrrlllllrrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrrrrlrlrl part_lrrrlllllrrrrlrlrr

theorem part_lrrrlllllrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrrrrlrll part_lrrrlllllrrrrlrlr

theorem part_lrrrlllllrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b35a35a6b435a762e46b4e73685d88366b1b361acd68d69cb40ec5d2769b0bac474b4eb16873a35b1ad82d9b4db04d9b1ad86cd8d9b05b4d8d9b1b3608d9a6cd8d9b05ad6c6b609b4d8d9b1b360b666cd8d9b041ad35a359ac3b1789b35b1ad82ed8da11e9b0bb13ad8da1769a20359ad1acd61e2e4ed8da17a6c23cc5d2769b0bac41b3635b0d69d2d1ad35a06b4d68d66b0d6cd8d6c175b1b426ccd9b1b360b5b3635b0475b1b42ecd135b3635b05da6c20d9b1b361d62e93b4d17623a5a762d00
  decide +kernel

theorem part_lrrrlllllrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrrlrl part_lrrrlllllrrrrlrr

theorem part_lrrrlllllrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrll part_lrrrlllllrrrrlr

theorem part_lrrrlllllrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd9366d8d82e71b34d9b0736686c9b36399b3639b0366c6c1399b25b3363648dc71b25b3636493669b361b34d9b06b4d9a1b26cd8d9b0d8d9b1ad86cd8d9b0366c6c16cd8d8da4d9b1b361b536826cd8d92d9b1b246cd8da4b669b46b6248
  decide +kernel

theorem part_lrrrlllllrrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d8d9a6cd0d9366c6cd86c6cd8d9b0d86cd8d9b02d9b1b1b26cd8d9b0d9b1b04d9a6cd86c6cd36686c96cd8d8da48d9b1b1b26cd8d914ec761b1b63b0d86cd8d9b073363c66c366c6cd816cd8d9b0d9b1b360d9b1b361b36366c09b36366c36366c6cd86cd8d9b0366c6c36c761b1cd8db0d86cd8d9b02d9b1b361acd8d6c86cd8d9b0d9b1acd6811b36366c366c6c366c6cd86cd8d9b0366c6cd86cd86cd8d9b0d9b02d9b1b1b26cd8d9b0d9b41b36364d9cd86ce6810
  decide +kernel

theorem part_lrrrlllllrrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x74cd9366d8db02e761b34d9b0736686c9ccd8e66cd8d9b0366c6cd813a66c973b0d8e6cd0d9237386c6c96cd8d8d924dd3687616d8dd8f0366c6cd8369b61b36366c09b36c6d8374da0b673636c1ccd9b1cd81b36366c1b635d8f0366c6cd811d368d6c6b60d9b636c0b66c6cd86cd8d86cd8d9b0d9b1b3604db1b1b274da36c6c16cd8d8d9366c6cd86cd820
  decide +kernel

theorem part_lrrrlllllrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrrrrlrl part_lrrrlllllrrrrrrlrr

theorem part_lrrrlllllrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrrrll part_lrrrlllllrrrrrrlr

theorem part_lrrrlllllrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad3535a6b43b25da688d68d725b3a760d8d924e5a762d1b35a35ac35a1b369b60b6e84dc9b1d8e3639c6c16cd9b1ccd8235c97a709ab992f4cd8d840d6e8975d31b09ad92ecd8da11ae91d3a3a760d8d92d69d86c6c6c92758ba4ed345d623a5a74b43a5d8e86d1b36366c16d34d9b1b3609d8e8d8d6c366c6cc2d69b1b36366c11ad93b36360b696c9acd9b1b040
  decide +kernel

theorem part_lrrrlllllrrrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b35b63c1aec7602ed8da13666b63b0d8ec761b05ad9b1ad823cbb1d0da176689aec746c6b60bad3610d6d8ec1ccd9b1b606cd8d9b05b98dd8e0d9b1b3609b36366c36366c6b61b0d9b1b360b66c763b0d86cd8d9b047638d9b1d83b1d1d8ec0d9b1b360b5d8ec1ae91b36366c1366c761b1d8ec35b1d81b36366c1763b0d8e96c366c6cd820
  decide +kernel
