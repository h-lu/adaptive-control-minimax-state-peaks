module

public import PeakReview.Proofs.MixM4.Part0069

/-! Mixed root 4, leaves 1375340 through 1394855 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrlrllrrlrllrlrlrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738f1e0e9e0d71d3646cda0ec766c1ce3b1b606b6366c6b0d96c73c359c036a6b546c74d6c8d8366e361ad86ce70db06cd6366cc35b386cd9d00e9d86674e671b0eb4d366c0ea70798db837439d18e9d878f0766c6d86cd8d81d9b0e6cd835cd86ccf1c01b8e63b83366c6cd86cd8f1e070d99b1cc69ad8ce6c3643a5ce3c349d2e54369c74e366c366cd81b3666ce06e366b0d9ad03b1c5cd8e70e6c73831dc3c3366c7386cd8e781b41b2dc6724e9c5e3c3639e1b830738d9b86dc0e71b39c367380d9b1ce3706cd8da6cd1b8e7000
  decide +kernel

theorem part_lrlrlrllrrlrllrlrlrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72d8dc6ce0dcc7671b03a6cd8d1ad635a6c6b80d69b3986b636ce074d98ec6ccd037471b8e0dac6cd9a1ad8e35cc6e81b4d9b0e71d8e03b8798763b41b6c35b0e741b4b98db38e0e9d878f075a6d86cd8d806e71b0ee360ee1d8758ecd03596c6ce61e362e70f1b63638074e2d9c6ce18ee1d866d8e78371b8360d6b2732dc66cc4399b8e1ce367361b701cd68d99b8d80d973392738b66e1b36186d35cb486ce6366d8e0d9b36600
  decide +kernel

theorem part_lrlrlrllrrlrllrlrlrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrllrrlrllrlrlrrl part_lrlrlrllrrlrllrlrlrrr

theorem part_lrlrlrllrrlrllrlrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrlrlrllrrlrllrlrlrl part_lrlrlrllrrlrllrlrlrr

theorem part_lrlrlrllrrlrllrlrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrlrlrllrrlrllrlrll part_lrlrlrllrrlrllrlrlr

theorem part_lrlrlrllrrlrllrlrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x76668dce39c39c60e37263a9e66cc1b63b0f1d8366c7360d69d86d8ecd06cd9b0d69b3601b9c672738e706cd8e7618d9d1b63b00764e6c73c1ce1cd639b03b8ae9c738035d8f0d9b81cccecd874f01cf2c1e663b334386e6730d5ace60d9b1b63b0735b0d69b3606b356370d9b35b00e71cce71b0d9c6d3b039c76386b4d67403b331e66c1d8f30ec79c0d69b361ad8e66e0369d8763b06d366c35a6ce7006e9d866e26e63b360db3367079b80738dc3a7618d6c761b670ee36000
  decide +kernel

theorem part_lrlrlrllrrlrllrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrllrrlrllrlrl part_lrlrlrllrrlrllrlrr

theorem part_lrlrlrllrrlrllrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrlrlrllrrlrllrll part_lrlrlrllrrlrllrlr

theorem part_lrlrlrllrrlrllrrlll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b60d99b1cb0d6cd86d366c1ad636c36670366ce1ace706cd9b0d9ae06cd6a36c371cd8366c6e1cdc0766738c36cd9835a6b4db06b8d9ad81ad3568d9b3a00db1c6ce19ac6d8d8db1c358e6c6e06cd9a366c366d1b60e67239c9b0d9ce1b361b36366c1b638d9873636371b00
  decide +kernel

theorem part_lrlrlrllrrlrllrrllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd98d9b8366c6cd60d9b46e1cdc1b638dc0eccd91b66cc1acd70d9ad8366b1ad80e719e274e8eb1d81b339c639c763b01acd9b0e5c9731ad2e60d9b361ad366c0d69acb5a46cd686e8d9b3601e53b2d90d9b1d86ce63ce3981ad36365cc6b606cd8d6c760d9b46b366c00d9b1b61b3636c1cb46d346cd8d9b0d9b1b60db1c6e1cb606cd8d9b1b60da6ad4359b3686cd9a0e6c71b638366c6d86cd8d839c738e706b8d6c760738e9c359b381b3568db0e6d1b360d9ad1b61b8e6c00
  decide +kernel

theorem part_lrlrlrllrrlrllrrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrlrlrllrrlrllrrlll part_lrlrlrllrrlrllrrllr

theorem part_lrlrlrllrrlrllrrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6edb0766d073a1b66cc36ce60e0dc59b69b61b4da0f68ec0eb366cd075a6d81ceb00
  decide +kernel

theorem part_lrlrlrllrrlrllrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrlrlrllrrlrllrrll part_lrlrlrllrrlrllrrlr

theorem part_lrlrlrllrrlrllrrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b39a39b0d9b1b60d639a68d9ce1b361b358d9b06e38e46cd8d8dc6c0e9ac6b6366c1cd39b307363a6b4367381b2e46cd8d738366c6d0763b0ecd1e6835a6cd39b03671b63b06cd369ac0d9ab51b8735a360d9b361b36c1b366c36c03671b3866d8e36c70d1ab99a1b36c370e6e1b83635a6cb646cd86cd9a36c1cce439a69b70e6c70dc7880db1b1ae469b3636c366c6e0e586e39b60d9b60d9c6e3703968d71ace86cd9b06b4d70d9b41b8e36701cb2e5c98dc6c6d19b368db0db1b0d81b39b1b0e719cda36c366e036a6ae67280
  decide +kernel

theorem part_lrlrlrllrrlrllrrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7666cc6d8db039b3366366d80ecd1b66c0d5d38ec61b334eb476381ceb035a6cd86b4d9b06d8e36c3671b81d4eb4366c6d86cd8db01b66c356cd835c6ce86d8d9ad81b358db0e73680dc733670d66ce0d9cc6cd7003a761b3635b0d9b1b41db361ab66c07666cc6d8d6c0e9b36366366d80eccd1b66cc06d8d8dc70e5a369c3b46da1b3636397035a6cd61b36366c1ad8d8db836c71b60753ad0d9cc6cd686cd6366c00
  decide +kernel

theorem part_lrlrlrllrrlrllrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrlrlrllrrlrllrrrl part_lrlrlrllrrlrllrrrr

theorem part_lrlrlrllrrlrllrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrlrlrllrrlrllrrl part_lrlrlrllrrlrllrrr

theorem part_lrlrlrllrrlrllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrlrlrllrrlrllrl part_lrlrlrllrrlrllrr

theorem part_lrlrlrllrrlrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrlrlrllrrlrlll part_lrlrlrllrrlrllr

theorem part_lrlrlrllrrlrlrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd3636364e6c8d9b1b1b361accd6836569ad1aad5a0d5a9b613699b33346d335686c9b4da30dac6cd8d8e61d9b1b1b3606d94ea86ace356b09cce34d3666c6c68d9cdc436569b1b2b4da0d6a6c42
  decide +kernel

theorem part_lrlrlrllrrlrlrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x771b1a3336ce29e651371d99a1ace9b36078f0eb1d81b58d67330e6b81d38dad0d86b70db0d9b360d66ce1b606cb638ecdb0783b26e6c1b835b26e1d98ece0738eb340d9c696cd8d8d8c798b66cc6b6187334bb84d9b1c99b3639e0d06b4d5a8e5b286b4d66e0dc6cd7303671cce4d9ce03666cd86cda01ce8ae94db14e957332d68d99a5b3364286d8ad366b15a8d6a6ad94235792ec77074ed06b4e0d9a65ad986ada1cd68d8b66cd9c0dc5b5a06b32d726d13699b2736366c0e761b8b9b3601ab94da3666cd83665ccd1ad32d680d6d69a6c3ad839b35a366c1d9ad603b34d1d9b1b81ad359cc0d5a9b386b3706ad8dc036c9ad99b21ec731d8856cd8ec4db228dc7456b4a6ca732b566c510
  decide +kernel

theorem part_lrlrlrllrrlrlrrrlll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2e4e71d8f03667389b39c0d9ad86b635a1b36366cd81b3a359ad836c6cd80ea765c86ccdb1d835a6d34359ad386b36680dce370db1872bb1d878e39c072e4b9c39c6c3666d385b4db073c39c0d5a6cd872b5360d65cc72d86d38da70b6c70da5ce06b4d9b0e59726cd806ce6c76686d69b1b6360ecdc06b6366c3566e06cd8ec39ce1e71ce035b1b1ad2e70e71b00366ce1b361b358d9b06d8cd986cd8d8e6c6c1b398d9b0d9cc6cd60d9b1b1cd9b06d8e39b601b3a3670d9cc75a0d9ad86cd8366c6ad91b1b36366c366c0e6731ce361b4e39c1acd8d65ac8d9b0d9c6b61b3600
  decide +kernel

theorem part_lrlrlrllrrlrlrrrllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b64d5ce39835b1b361ab361b3626b636365cc6cd8366cd86cd80e6d8e8e9c3593671b63b06cd8d9b00dcc9ab6358d59b8366c46ec7474e1b388366c6c9b36339986cd8d9366c66d04
  decide +kernel

theorem part_lrlrlrllrrlrlrrrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrlrlrllrrlrlrrrlll part_lrlrlrllrrlrlrrrllr

theorem part_lrlrlrllrrlrlrrrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x764cbd8ec35c760e1e719a30
  decide +kernel

theorem part_lrlrlrllrrlrlrrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrlrllrrlrlrrrll part_lrlrlrllrrlrlrrrlr

theorem part_lrlrlrllrrlrlrrrrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd35a6d0d9cd0d9b361b39a0d99c8d9b1b4736360e71d8ec1ae359b41b3a74369b3606cd68db0e6d1cd8366c6e1b8db00d9b1b5a1ce39c36ccd9c06ccd98e66b41ad8d9b0d96c738e71c0e6a6b6359b01ce8d8dd1c1b6366cd839c738366d86b9c074e3a760db1ad86e0d9b1d61b8eb03b1d8763a3a7606b4db0d9cc6e660365cb9274e336c6c6ce1ac1ad35a86ce6399b38366e06ad4e65b38e630d9ad435b1b3986cdb0039b86c6d8d86b1b35a36366c6d839686cd36c71b8ce41cd8dc39b0e70d935a6b46ccd9a1b361b38c366c9b398d9c6d180
  decide +kernel

theorem part_lrlrlrllrrlrlrrrrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad36c3670d9366c6b636c1cd366839c66e8d8366c69b363683b1e1cc6c9d3a39c6c366c6ce06b4d6a34d6c6c6c8d69b2e591b361b4d6c366c035c7661b8e86cd89ad3c8d366c6c8733636713a66b3272d586c9b6363640e71a69b3634d1b366c84
  decide +kernel

theorem part_lrlrlrllrrlrlrrrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrlrlrllrrlrlrrrrll part_lrlrlrllrrlrlrrrrlr

theorem part_lrlrlrllrrlrlrrrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d9373360e3a93a9b36391d9a6c84d5d8e61b334ec76073a8766723733660e1b66c356cd8366b86e361b358d9b80dc6ce6366c366c6cd80db34738d70ec760d9b61b81d9b1b31ae3600
  decide +kernel

theorem part_lrlrlrllrrlrlrrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrllrrlrlrrrrl part_lrlrlrllrrlrlrrrrr

theorem part_lrlrlrllrrlrlrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrllrrlrlrrrl part_lrlrlrllrrlrlrrrr

theorem part_lrlrlrllrrlrlrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_lrlrlrllrrlrlrrl part_lrlrlrllrrlrlrrr

theorem part_lrlrlrllrrlrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrlrlrllrrlrlrl part_lrlrlrllrrlrlrr

theorem part_lrlrlrllrrlrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrlrlrllrrlrll part_lrlrlrllrrlrlr

theorem part_lrlrlrllrrlrr : start.l.r.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1af16e66cc3c398d5ac6d447cc84f1674ec31c798ec396b4db0da6e07a7606d6cd1ad366c0f3a06cce4d68db1b43a761ad3639703666c9b5874d669b01d9c6c3d8db03b3670d9d81eb1d680d69d1b63359b06ce339635b3870ed1b61b36370e67800dbb636c1c76c30d5b6c7360f3836d6c35b41e70039c675b3438ece3671b381f303b26ec9b070d69b86ccd9c1ad98d6ce073ad0d9a726cd8e6c06d39c66b439b34e4077a3b5a0dc3a600
  decide +kernel

theorem part_lrlrlrllrrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lrlrlrllrrlrl part_lrlrlrllrrlrr

theorem part_lrlrlrllrrl : start.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrlrlrllrrll part_lrlrlrllrrlr

theorem part_lrlrlrllrrrllll : start.l.r.l.r.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccd8e6730d9b1b38d98359b1cccd8d6c1b38d69b03ad35a1b363666c366c6b360366c73361b36366c1b38d66c35ac1d66b4366c6cd873366c03c67631d9b0cd6cd861cd98ec3731c39b31e366c1d8f3806d8db0cd9c63959ce30d69b361b31ad1b358d98d61b366366c336c6d870359ac6b61ab5363566ac0753b48d76239cc71b387635b1b0ed8c371b4e879c06b363668d99ccc6b4d80763398ee19e70f03671b31e369c3ce0d99c0d66b1ad1b4cb369b46356738c1b334d66c6ce03ad3b1686ccd8d9ce1c6ce0d66c6ccd8d9a00
  decide +kernel

theorem part_lrlrlrllrrrlllr : start.l.r.l.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7969cbb10d99ac7398e369c1acd8d99b1b340eb4d68d9b1b36036b4e5a1b36369c6cc366c6cd3581d69cb91b36366c039b636c1d9c1d36c6d83b381cd9b361b36683b36c0e9b3668d9ac1d6c6d80766c2d9b1b361b36366c0db3619b4ccd9b1b3603ad35a16cd98d9ad0d9b1b3606d9b360cd6c6c786cd8d9b0072e4e5c8e71cc6cd8d9b0ed0d9b1b361d806eb45cc758bb3610d9cc71b387636c6d83b38371b4e1e606b363668d9971b8e7072b36680f2e4f1788d9b1d38e600
  decide +kernel

theorem part_lrlrlrllrrrlll : start.l.r.l.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lrlrlrllrrrllll part_lrlrlrllrrrlllr

theorem part_lrlrlrllrrrllr : start.l.r.l.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x74ecd88db0
  decide +kernel

theorem part_lrlrlrllrrrll : start.l.r.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_lrlrlrllrrrlll part_lrlrlrllrrrllr

theorem part_lrlrlrllrrrlrll : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a3666cd1b398396b4e8366cc70e68d9c6ce1ce38e7383666d06b4d8d66cc6b606ccd66c36c3c90f4e85d89a6b38d9b1ad8356b4d0d6b1c435a71b36366c369c1ab4d9cc1b33635c8d9ac6cd1b38d836719cd1b36366c366c6d01b398d9a3666c6d34d981b36356a6b50d9ad06d397435ce186cdb0d6c6b60e6b636c0d9b1b1cd9b035b31b3366c361b66cd1b3606cd9b0e5c39b36366c0395a6cce1ab39c61b2cd8e563666b1b36360395ca6d1ad386b63335b1935cd0d996d326d06ce364d66b1b601acd98ec395b1cb8da706b4d660e99b398e8366cd86d8374748e719ce706b361b36c358e6d8db0366c6c78d9b01acd63670e569b36361ab4dc06cd8e5729ad0d9b360e5ce1d00
  decide +kernel

theorem part_lrlrlrllrrrlrlrll : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6dc366c6b60ed8db03746b1d9b03cc6b366c366cc1d99b36606d6c3671c3b36366c0367166cd8d86b366c61b3636c393636cd86cd8d9b0369671b36c39603665cc9ae51b3636c3366cc6d868d96d8e21b36395ca6b5073369c396d380ecc678c72ecc4766c3b839ce1d83b3635b07b60736c6d0ed806d8e2e36c6d1b0e56738c359b361b3661cb1b3366cc366cc6cd81ad8d8cd8d6c6b61cb035672b1b386d8e2cd6c7198e5729b00
  decide +kernel

theorem part_lrlrlrllrrrlrlrlrl : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b933ad8d6c1ec1db1b60f60766cd83c3ce366c1ec03666cd86cd9b06d3361ad9b360d99b361b3606cd98d9b0d63666b61b36635b01b36366c366c6cd8366cd86d86cd7303ad8d686cd8d9b0d99b340d9b1b361b36366c1b638dd06b66c6cd8366c6cd86cd806d8e2d366cc6cd986b0e659ad8db0c3666cd86cd98726d1b36366c366c6cd836c71ba06cd98db0d34d99b361b366c1cb600
  decide +kernel

theorem part_lrlrlrllrrrlrlrlrr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74d9b361b36683b66b03b1b358d9b0766cd80e6b4d68d9a6cd81eb3681d366c6cd86cd366c0ed66b40366c6cd872d8770d9b1b3606d8d8ce36d86b635b01acda359b360db1c6da0ec6cd8d9b0d9b1b360366b46cd9a1b4e3707670d9b361b36600d9b1b4669b366c36c34da6d06d8e2db1c4da1b36366c366cd836639a366c6cd86ccd9b06b638da740d9b361b61c9a6ccd9b0d9b30e4d69ad8072b94da356a70d9b1b466cd98da31ae686d38b6c713680
  decide +kernel

theorem part_lrlrlrllrrrlrlrlr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrlrlrllrrrlrlrlrl part_lrlrlrllrrrlrlrlrr

theorem part_lrlrlrllrrrlrlrl : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrlrlrllrrrlrlrll part_lrlrlrllrrrlrlrlr

theorem part_lrlrlrllrrrlrlrr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x76366c3b383719e60ec6cd8d6c1d9b606d8db1b43b3603566cc6b3661b636c3636c6d3683959b6380d69c6ce1ccb369c58d5a9b06cb4d69c6cc0ecc6731d2ecc47638e70ecd87c1e70f01ce339c730d5ac35b1b61b1b36c35b1b606d3633671835ac6b472b369b18d66ac0359d1d86b6363b38359cd81d8e70d6738c7381b335a6c366cc369873398e6730d9c6cc6d8e367035b1ac6ace6635b06b4d69b300
  decide +kernel

theorem part_lrlrlrllrrrlrlr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lrlrlrllrrrlrlrl part_lrlrlrllrrrlrlrr

theorem part_lrlrlrllrrrlrl : start.l.r.l.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_lrlrlrllrrrlrll part_lrlrlrllrrrlrlr

theorem part_lrlrlrllrrrlrr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d99e3398f19f0c0e3b99ccc1ec0db3d18d798866be8e1c7b0cc383a7991ae3b0d6760ec6cdb076c1b63b80eb172b36c70eb01cd69ad1cce63b19d8c07ee0f04ece399cc396ce3806bc673c1e38d83b1b36366c1ec1e35c3b6073666cd0f43b1b36366c1f3806cccda369ac366c6b6360d99a7472cda1cd9a36c6b00dba4ceb4679b0f0763b60d80eb61d8eb60f90f33876d81d8ecda03a761b1b38d9ad86b0e9d806b35e31cb4739c38e670e6cda1e1cd9b0f000
  decide +kernel

theorem part_lrlrlrllrrrlr : start.l.r.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_lrlrlrllrrrlrl part_lrlrlrllrrrlrr

theorem part_lrlrlrllrrrl : start.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrlrlrllrrrll part_lrlrlrllrrrlr

theorem part_lrlrlrllrrrrl : start.l.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ba74798e86ccd366c6c39b6073b0cd9a6cd86ccd9b039b34d1d981ada6d86c6d30798e8e731c39b4e1e7073670f303b16cd8d9b0d9b1b36075a3366b636c0758b66c6cc6cd8d983b3619b36366c366c6cd8035a6d1b36366cc71cc06ccd8d366cc6c3a76683669b2743a6cd8d1d9b1a13b4e1ce706d9b0db3606ccd98e6c366cd873a0eccd1b66cc0758ecd8366c6c6cd8d83b36366c366c6cd80db346cd8d6361d9b1b1b3600db4c9ab66c6cd87386cd36c3806cce4e64e99ce31b4e369c0d669b361acda1b26ccd6399b1b1b360d69b35035d93a1ad38d9c364d99b363a1acd9a03b19a74e26cd3633666cc3571ab50d9a46ae6cc746d4e86cd880
  decide +kernel

theorem part_lrlrlrllrrrrrll : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2d366c6c3566b383664d59ab61ad3353669ce1cc1b38d69c0d69b4669b35a3634366b61d686d63b06b626cd63b0d9b1b3639c1b99cc0d9b346acd606b358d66ac353671ab36586b640d999b1b33635a1ab36356b06b389ad4d6a34e711b4d9b1b0db3360da9d4359ae136569b32d1ab4d5686ca0
  decide +kernel

theorem part_lrlrlrllrrrrrlrll : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1da64ddb0ee0dc373618356c9b3364d9b06cd8d366b47381ce8d9b1b26cd8d9b01b64d66b1c8ecd8d906cd8d35a366c69b3426cd98d9b0d9b1b360db1b86d8dc0eb476686cd8d9b0d9b1b603659b361b3364d9cc1ad366c36c6b60d66cd1b8d9ad8073a8d9cc6cd61b36366b40366c6c6d8e1a6b46cd8d9b0d9b1b360d66c1b36358e70d99acc366c6c6cd86d33600
  decide +kernel

theorem part_lrlrlrllrrrrrlrlr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d6738370db26369b34d1d99a13ad366c1d69b60758ecd06b9b0e59ce839d06b6369b4366c6c6d8d839c6cd8d9b0d6c6d80d6cd1b363639c1cd9b1b1b3600d9b1a6cd8db06b91b38d39c6c1b36364d9b1b360d99b1b6339c06b36393667330d9b1b26cd8cd681b2b4d999a26cd8db0db1b0d8d9a366c6cd86cd8db073363968366cd86cd86cd6366c1b8ce61b363639b1b06ce70d66b0d9ce1b358366c6c6e39b06d8e366d803667266cce4c6b6686ce34d3666c6c68d6cd00
  decide +kernel

theorem part_lrlrlrllrrrrrlrl : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrlrlrllrrrrrlrll part_lrlrlrllrrrrrlrlr

theorem part_lrlrlrllrrrrrlrrl : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd9b1ad83b6c0ec6d8da1d9b03b358d9ac1ecd81cd9b1b360eb66c0369b46c7636c6d06cd8cdc6cd81ce366366cc6cc3a6cd8d9b035b1b361ac7635b1ad8036659b3635b0c72b39586cd98da334d99b361ccd9b072d0db1c59b366366c3606b4e3670e65b326d1ab94d80dd271d9b0f0f38783b361e1d9b43d806cd8d6c3636d1b6368369b466cd8d9c0d99b361b3366c1b366366c1d9b0d66cd86cd9b01b366366c39636cd86cd9a366c03959b3631ace7186cd9b0d98d366b1b361b0da659ad8d6c300
  decide +kernel
