module

public import PeakReview.Proofs.MixZ13.Part0036

/-! Mixed root zero, proposed leaf ranks 12733446 through 12755628. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrrrrrrllllllllrlrrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd98e668e66ce361b4e360e9b46d8da0db1b1b331ada35a3671b186dc399b0d6b61d38d603699b4d8733987334d4e5a6b0e9a74d60356a6ad3599a1ad4d5ab41b4d6a366b50356b31ad986ad96355acd06d3635a9ad06cd8db0d9b1b60399ce361b638d86b4dc6686e635b30dcc6b6606b68d68d9b1ce1a3669ce330d6cda1b4e3661ad9b0da71ce3601b4d4ce66c359a9c74d68da81ab36666a6cb50d59b2d356835acc6b581cccd36668d699ccd3435969b2d1b334d36c71a6a0d66b1ab4d6c0d9ad46d86d8db00
  decide +kernel

theorem part_llllllrrrrrrllllllllrlrrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ccd8cd4d96a359ad86c6b31b336c3636718365a6cb46e63364d6ce19ac83569ab46cb34e5a6a1ab4cd999a6ab5035b1b61b6360d6a6ad51b356a1b35a366d06ce36703a5b333663a1ad99b261d93a1d3a31b3566a366ad435ac6b60e71cc0
  decide +kernel

theorem part_llllllrrrrrrllllllllrlrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llllllrrrrrrllllllllrlrrrl part_llllllrrrrrrllllllllrlrrrr

theorem part_llllllrrrrrrllllllllrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llllllrrrrrrllllllllrlrrl part_llllllrrrrrrllllllllrlrrr

theorem part_llllllrrrrrrllllllllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllrrrrrrllllllllrlrl part_llllllrrrrrrllllllllrlrr

theorem part_llllllrrrrrrllllllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrrrrrrllllllllrll part_llllllrrrrrrllllllllrlr

theorem part_llllllrrrrrrllllllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7c9d0e9c74d836c6c731cdb0e6d06cd367306ad963369ad1b5a0d6a5b359a36a06cd69ad0d6b435ab1b40ed1b4db0764da3a6d0e9b460db1b7073873c39c1d3a3369b47381b364d9b2366c6cd8366c6b60d9a6c6b1b3356359ad0d5a9ab501b638e70f19e383966cb60d6c99ae363661b2e66c1d3356b4c7500d5b1b1b4d668db1b073399a7341b3366c35a71b35c36c0d9c6cce6373a01b2b59b1cc6b0d9c6c6cd8d83956b63986b63636680d9726b4da33991cb693946d64d6b19b3623a6cb641ad335a4e9cc71c8d696b3649b366c336c4356b34b51b36940e5c6733931b368d351b34d9a394db1b1b8d8639669b636c39c341d3393a66b630d72d26ce541b36a98daa6c0
  decide +kernel

theorem part_llllllrrrrrrllllllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrllllllllrl part_llllllrrrrrrllllllllrr

theorem part_llllllrrrrrrllllllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_llllllrrrrrrlllllllll part_llllllrrrrrrllllllllr

theorem part_llllllrrrrrrlllllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9a6cd835b3636c0e6b471b366c1ccd835b361b6706b638d9b0e66d80ecd872d9b1b3606b4e366c35b30d9b1b41da396cd60d9b1b361b61b8db0db00f2746b66b1ad83b381d3a36b63a1d981d670eb630db16b358da6c6cd8d81ad9b3580eb1e61d2d9b1b35835b4d6c00db16d89ca6cb64c6d2da4e5397261ad366c38da6b470d6b45b62366b16e26d8b64356b16b35a26d62db11b2da4db16c80ec71a9e638d661adb0ce64d6cd871b38c1ccec635d8c3a66b631d336c606cab54e55a8dc59a9b2cd46cb353659a80d965b638e49cab6c71c91ccdb0d70d3b19cd86b8728dd1b5a1b61b38729b3568dac366b4371b0e506ce55a72ae541b356a9cab950dc0
  decide +kernel

theorem part_llllllrrrrrrlllllllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b96639535ad31ad586b563a1cb1b636c36c6d0d872ba7198367196cdc34d1d38e70ce66ce18d9ba1b61ce1a0e5cab69c6631e54ea72a0eac6ea1d30
  decide +kernel

theorem part_llllllrrrrrrlllllllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b5a71ad36835b360e66d86c35acd8d66cc1ae71b606e8e373a0d9c0eb661ad74c1e6636a3a68e64767334397335a6c0d9ce1b61b380ed89e46b5a9ab51b35a0db81db13a35ad356a366b41b6701d6c6e1d83cd8e0d96ad4ea359ad1ad399a06b6c0ecce63b0766c706d8b56a6ad91ad368e669b340d6cd9ad00366b3616d899b58b6c4e51b58b92db16d89ca1b3358d99b0d6c6d86cd8e6c0dad0d9ab46b35a1b60d9ab4d56871c8d66b1b3369b06d86cd8d9ac36c1b359ac38d90e669b1b3639c1b61ab4e35b46c36c1b55a6d0e391b34d9c68da366c6ccd870d9acd61c6d880f19763351b8ccd6d866a1d339399e30e99e274cdb181ab953ca8db1c65b638cd1b4ab6999a80
  decide +kernel

theorem part_llllllrrrrrrlllllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllrrrrrrlllllllrrl part_llllllrrrrrrlllllllrrr

theorem part_llllllrrrrrrlllllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrlllllllrl part_llllllrrrrrrlllllllrr

theorem part_llllllrrrrrrlllllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_llllllrrrrrrllllllll part_llllllrrrrrrlllllllr

theorem part_llllllrrrrrrllllllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b53724e9add1870e73a1a9b5a6c369721b4d99d3a30e683a6b3983a9ab5274b2d6c71c98d6a6a874365a74e8cd19ab58e3a74635a6b61b1b4da30d5a86ace9d19a335c9cb9d186e8793c8c6b63599b330e74369b4706ad41ad935ad486b56a635ab530f40
  decide +kernel

theorem part_llllllrrrrrrllllllrlrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce39c34e71c98d96a366b46cd686b635b06ce391ad8db0d9b0d86d8db0e9d0d369b47386839c7266c9ab51b368db0db1b0e58d9b1b38636c6d1d3869ce39c30356a66cd8cd3666356a1ab4cd9c59aa6ad40
  decide +kernel

theorem part_llllllrrrrrrllllllrlrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6339b18db16d8c359ad0da5b3631cb691cb935c8359ad866cd8c6cd63366c46b4dc5a1ad98e366b4635b19b3630db19b89b6339c40
  decide +kernel

theorem part_llllllrrrrrrllllllrlrlrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x733353666a35a6c6b4d60d9c66c9b3351b4e358e58da71b1ccc0d99ad1acd363599acc0d9ab51b356a1b358d6c0d66b46ad4d5aa1b36366c1ad8db0db1b035699ad358da1ad336669b31ab506b4d686d8da3a741b35a366ab50d6c6b60da71ce03a674d87386e6358db3872d0e67381acd8d9cc6b41accd668d99acc3566cb46b339668369b1ad35a06d3635b31ad0d9c6cd8366c6cda1b38d9b01d363a6c3a7436cc73346d396874da3a6d03669b33583569a9ad335986ad3399a6a6ccd41ad8d6b035a6b46ccd98d66cc1b36366c1b358d9ad0d6c6b600
  decide +kernel

theorem part_llllllrrrrrrllllllrlrlrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d666b31b33660d9b1b360d9ad1b356a1b36366c0d9b1b361b366c1ad8d6c366d80d66b1ab3399b06cd686b636c3a741b36366c366b4369b47380d99cce6361ab661ad35a359ac6b60d9b1b3606cd8d9b0d9cc366c6cd86ce606cce66c6c35a8d66b1b34d9a1ad35b0366c6cd86cd86cd8d9b0d9b00
  decide +kernel

theorem part_llllllrrrrrrllllllrlrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llllllrrrrrrllllllrlrlrrl part_llllllrrrrrrllllllrlrlrrr

theorem part_llllllrrrrrrllllllrlrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llllllrrrrrrllllllrlrlrl part_llllllrrrrrrllllllrlrlrr

theorem part_llllllrrrrrrllllllrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llllllrrrrrrllllllrlrll part_llllllrrrrrrllllllrlrlr

theorem part_llllllrrrrrrllllllrlrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d58db0e9d0d36c6d1d3a1a356a366a6b474da39b06cd4d68db1ad1b3581b33663599cd3606b598dac3a741acd4d99b30d669acd359a0d9b1b35a0db1b47381ada635b4c3634d6b31ad69874e86c0e9d1d269d38e70c6ad46b4da3669b360d69ad0d699b4da1ad836c6c7383566ad35686cd5ac1b35a35b06ce390d6c9d4749a6b5a636ac3a74360356a5d38b4d9b19a368752e656ce2d1d40
  decide +kernel

theorem part_llllllrrrrrrllllllrlrrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad3699ce236a3c9ad6b18736835a6b35a33a7186d46da4e99ad8d68c3a6b40
  decide +kernel

theorem part_llllllrrrrrrllllllrlrrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e64e39a6763a1cccdb1b06b935b3039c7386c74da3a6d0e706ccd99a1ab4d4d9a6cd0d699b3353666a0d6c6b660399d331cb4e5cc3635b27a460f38b9c4d6a1d38e99d31ce1b98d68da6b439c7381b363669ac075729c3a673339c39ac71ce360d66b403ad46ad9a35cc35b631da41b6366c366b43731b9836c7346cd86b5b0d6d80e9b19d386d35a339b46e80d699b3364d96a1ab399a9ad41ad5a635ab4c07363a5d31ad6c61d3a1d3a306ec78738738e7074e33a71b039c5d3b09ae711ad8e6635b1ccc3a6d1d8da0d99acc6cd36661b635a36c6b40d99b1b3986b34d68e67340372e4d72361ccba7136a366a674da39b06b64cdb1b361cd606b535b4c00
  decide +kernel

theorem part_llllllrrrrrrllllllrlrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llllllrrrrrrllllllrlrrrl part_llllllrrrrrrllllllrlrrrr

theorem part_llllllrrrrrrllllllrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llllllrrrrrrllllllrlrrl part_llllllrrrrrrllllllrlrrr

theorem part_llllllrrrrrrllllllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllrrrrrrllllllrlrl part_llllllrrrrrrllllllrlrr

theorem part_llllllrrrrrrllllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrrrrrrllllllrll part_llllllrrrrrrllllllrlr

theorem part_llllllrrrrrrllllllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad38db1c2da71b3638728e5c972db1394366c6b586e38db06e638e46b36c369c6d8366b471b8e06d368d6c6d836c71c8d9b1b3636c1ad8e36c40e66b4d683956ca9e546ce34b66c69a8d9c696ce36393941ba703d49d3471c8
  decide +kernel

theorem part_llllllrrrrrrllllllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1aba74668e71c935c9d1b1d3a31ad33a6c6d0d699b36636a0d69ad0db1b474e81ae958366d86ce1ca6b635b30e66d0e51cb6358e9733663a1ad6c98793d21d3a30e6d1b4e1ca0d6ad68c72ae54da9a0d6ad4c6ad535a72a1d30da6d1d386c6ce3670d1ad46cd68d9ab350d6c6b60da6d1ce0d9b1ad86cd6c1ce39c0e9d19a6d368e70d81d38cce71ce18ea366ad351b3569a86b58d6ac1ce39c1ad8d6c35b1ad839c721d3a334da7472681ab5337169b8b470ea5ce8cd366d19a3a81ad5a98d6b4c3d2740
  decide +kernel

theorem part_llllllrrrrrrllllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllrrrrrrllllllrrl part_llllllrrrrrrllllllrrr

theorem part_llllllrrrrrrllllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrllllllrl part_llllllrrrrrrllllllrr

theorem part_llllllrrrrrrllllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llllllrrrrrrlllllll part_llllllrrrrrrllllllr

theorem part_llllllrrrrrrlllllrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f1d87663b381d753a0ed681b3d1f2035ccec70e66e4c74e36c703672e980f2672762d69e4d8e706d9b0374ce70396b9c68eb06e581b3c9c793074ba6d0dc36c746d8da1b0d9b35a741b370728d99ce361ae61b364ce71ccd86cd839c66dc36c36701ad69a3ac35ad31ad6981b2d3536cd86c738dc31b98d3660e5a6a6e63635ce18d99b30365a66b636363998d999b21b2d3366c7386c6e3631b33640d6ac6d86d58db01d38e9a3a71d0d72d31ad6987a4e8738c0ee38761ae9c31db1c3cc366d86e0762d974d8d86cd9a0e5b58e0d67339366c86d686ad339c73866b26ccd90d59b4cd365a06d8e36c7035b335a6d81ae71b606b5a63ac3a6d0e67006b9726b43ac3729cb9336635a1cae99a396a6d8cd00
  decide +kernel

theorem part_llllllrrrrrrlllllrllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d4ce572d1cb670b94d9c6e38672e4c1ad4d5e4b40
  decide +kernel

theorem part_llllllrrrrrrlllllrllrlrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x76d18e8d6d8d870ed68e1d1cb6c6d8360e5ad8d730e706db1c1cda38da9ab9686cda8396ce078b99ce1d3a3a6d06b4d6c0e5b35a8e0da6ad9a1b686ad968d7319a6ccd9c336436a72b69681b3371b00
  decide +kernel

theorem part_llllllrrrrrrlllllrllrlrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8e35a72d1cce4e71b70c1ad4d69b340e5b6360e6c6e1b356a366c1cb67036b471ad3399b31ad4366ce4da072e9d06cd5a8db0d9cb4d46cd5a839c7380da6d86e1ba36c639d86b5b0e0d9ad1b3666cc0e9c76638738e9b406cda370da9cb4da5a1b35a81ab94e576334369ad68356ccd1accd99a686ae53659accd0371b1cd8dc06cd8dc73a0d9b839b61b366c361cd8d9ce1b0738d9b1acd839c6cd8d9b01b670da37386c36b1b586d6c396cc0359ad36721b5a1ad3537319b26e4cd90d59cb4e5a03c99a6e63391b668d8d6636cd86e61ce370c1ab968e6727938dc906e36335371c66c8d6c71ac6b1ad8d8d9c399a0da5a7333346ce370e364d9b1b361b1b3301cda8db0d9ab51b600
  decide +kernel

theorem part_llllllrrrrrrlllllrllrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllrrrrrrlllllrllrlrll part_llllllrrrrrrlllllrllrlrlr

theorem part_llllllrrrrrrlllllrllrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1af263b4c66d69ccf2706da0db8cd9c036f260
  decide +kernel

theorem part_llllllrrrrrrlllllrllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llllllrrrrrrlllllrllrlrl part_llllllrrrrrrlllllrllrlrr

theorem part_llllllrrrrrrlllllrllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llllllrrrrrrlllllrllrll part_llllllrrrrrrlllllrllrlr

theorem part_llllllrrrrrrlllllrllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ecd8c76d1c1da63d21d6b4d6c39c0eb66738d86b601b3e47c80dd3393c99adc70c793396d8e1c0e6b40
  decide +kernel

theorem part_llllllrrrrrrlllllrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llllllrrrrrrlllllrllrl part_llllllrrrrrrlllllrllrr

theorem part_llllllrrrrrrlllllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llllllrrrrrrlllllrlll part_llllllrrrrrrlllllrllr

theorem part_llllllrrrrrrlllllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d9e4ce9c18ee30e5ae4e536b5638791cb6c6c386e98ce5d3860da6bc9399a06dab1c0ecf274793a0c766b91878ba669d38d1b63c34db38761b3072e63a71e274e3b1c035ad4d728e6b500
  decide +kernel

theorem part_llllllrrrrrrlllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llllllrrrrrrlllllrll part_llllllrrrrrrlllllrlr

theorem part_llllllrrrrrrlllllrrllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb4cda71b4da1c738e70c72ccd90d699ba70e37384e5b20d699d3a39c34e7198d5a1ad33a71ce19ce331ab40
  decide +kernel

theorem part_llllllrrrrrrlllllrrlllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b366a6d0d6b4c35b26b5a43a7473835acc6b5986b635ac1ce30d5d38cc39d1ce1ce1ada370ec741cccd39b1c7381ab359ac6b43566ccd98d6835acc6b56981b3358e66c399a6a6ad1b4d68da6c0d9b1b34d6835ab1ad5a61ad8d6b01ad35c8d8e9d18d6b1ad661d3a1ce3035b31b51ada4f48738c6b5635ab0d6ac6d83961ab9c661cd8d8db86d83669cdb0e70369ac71b98e86cd663a3b1ad9873680d9ccd935a1b366c9b41ad5a635b2d3036719b31ab473371c399b0d9b1ac1b3364d68d9b4738dc1b8e361ad8d366606b3353699b30d96a6a733635a3999a81ad698d6ac35ab1ad580d6c9d474e874e8c6b5698d6cb4c35a790e7180
  decide +kernel

theorem part_llllllrrrrrrlllllrrlllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x75cc6d0db4e835ac6d86ce5a635ab0738e703c9c6d38e9d0d83b8e39c399e381ad9a36c35a66cdb18d6a1acd9c9ad01b39368dc78c6e398366c7368e6c0d9c6cc73351b6635a3731ac1ccd9399a35b361b3361b6399c0366ad46b561b365a6a366b4d4075cc6d8369c6d63683699ce4da1ace71b06ace6c6c3566cd935a06d8db0da6d00f3871cb5ac6d83721ccdce187678e1b60e5b399b0dad0359b8d86d687334d68e6d1b3638738d660d69a9ce36c6399b4c06d8e8dab1b603b4e872da706b668db0d9b364d1ad9a683a71d3a00
  decide +kernel

theorem part_llllllrrrrrrlllllrrlllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llllllrrrrrrlllllrrlllrl part_llllllrrrrrrlllllrrlllrr

theorem part_llllllrrrrrrlllllrrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llllllrrrrrrlllllrrllll part_llllllrrrrrrlllllrrlllr

theorem part_llllllrrrrrrlllllrrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e38f6c47c82e5b1cce1e87a8d66e346b661d4e635cd3039b07363d1cd5b03ab46d3a35b27507340d672da9c368d987399a1ad4dd193969a6d368e9d0d1d439c69d8e8dc61cce9c74e868e71a80
  decide +kernel

theorem part_llllllrrrrrrlllllrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llllllrrrrrrlllllrrlll part_llllllrrrrrrlllllrrllr

theorem part_llllllrrrrrrlllllrrlrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d8ae66d4da8da9d4172356e5ce0b0e71b3619b389cb33661cea39b50d9ab561b356b0371b83786e135ab51ad586b598d6ac1cb1b8d8db1b60e072e70b94d96c8dc6c736a36c1c9b3709b636c35ab1b60d8d9b1b36180
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cdb0e6d836b686d6d039d1ce8736c39b6036ce1b3986d8d9b06e63730736b0d9d1b360e6d1b36360ec6b69c1d8d6d3803969cb46d8d8e71b18db1b1ccd8c1ad35a39c6e4c7336981b33535a369c6c73346ce34e660d969ad1ccdb0d8d9c6399b869b300d9c6c6cc6ce363661b371c366c399b8e1ccd81b70e36635b866c8d9b4738dc1b38e1b368e71b8371c6c06b4d35a68da66d30d99b1ac6ccd351cce6358e6731ad01b365a6cb4366ae50d66acd586cd59ab00
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrlllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7368e6d836e1b703673a1b8db6036e1ad86e70d9cc1d8dcc1b6b0d71b0e6d61b3a366c0e9b47636cc0395ccd1cce4db1c6b6306b535a6ce41accd3599b23666c6b1b4e358e660e5a6cb46b8cd366c71acc036666ce38d1b3367386b072b6c668e666da3636606ccd69a35b30d666ccd346ccd69b01cea39c36a6b51b35a80
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llllllrrrrrrlllllrrlrlrllll part_llllllrrrrrrlllllrrlrlrlllr

theorem part_llllllrrrrrrlllllrrlrlrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8e71ce0d69b37036c71b26d8cd91b35c3666c366b46ccd81d339399c8e746cd8c74d8d9b1c0366d46d86cd5a8d9b503672b65a1b357286ad4d666b30d5a9ab66681b3636c6e0366c738e706b366c1cb4d4d9b1b3346ccd9835a6736399b18e66c81b636c35ab1b606cd969b2d0d9cae50d59ab3546cd969ad0366c6d3680
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llllllrrrrrrlllllrrlrlrlll part_llllllrrrrrrlllllrrlrlrllr

theorem part_llllllrrrrrrlllllrrlrlrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a3a6d839c36b61ad9b074ec0e6731b1d368e9b439c0d99a6ce33646ce34d9ae1b381d334db19c8dc71c9b8db0d9c606b34d668da71b4e0d99a9b3351ad36366c6b403666cc733986b3366c68d99b63606b4d8e6731ad074ea3a9d435a6b46b4d6c03a6d874db07386b66c35b360ec76073398d8e9b474da1ce06ce3364d99a8d9b8e1ccd86cd8e66c0db19c9b2d1b8d68dc71c371b1b8e303599ac6d33661b3353568d9b1ad1b34d601ad38d698e99d30e66c6b1ccd8d61b98d8dcc6b40d69b1b3358d6c0d5a9accd6686acd99a6ccd06cd68d66cd00
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6e366371b30dc6ce1b8d9b036726ce46e398dc73035a69ad3474d8e9b06cd8d6371a6a3731ad1b98d680d9ab9686cd5a86b359ac366b3580d6a6ad661ab5356ccc1acd68d69ab506e370d9b1b60366c9ad1b8d9b0dc6cd06ce4da371cc6ce606b34d68e9b1cd0d99a9ad1b635a366b01ad58d6ac35ab1ad581ab4d666ac3566ccd36668366b46b356a0db1b61b63680
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llllllrrrrrrlllllrrlrlrlrl part_llllllrrrrrrlllllrrlrlrlrr

theorem part_llllllrrrrrrlllllrrlrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llllllrrrrrrlllllrrlrlrll part_llllllrrrrrrlllllrrlrlrlr

theorem part_llllllrrrrrrlllllrrlrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x766e1b60e786f0395e29cae50ecd9b0db06d6b1b607368dc3672d39686ce572d036cd80edc370dc6e07a8ed9a0f47a81e2b94f15f0a1dc6e1d3b0738f1e039d86e1b34d68e791b631cd8e5b860d69b46e39366d300ecd1b71c8763cc1b38d366c6cc36c6c6d9c366c0e71c9ce3646db0e636733706cce01acd6a366ad9686cd5ca00ece19ab94dc87670f236cd5a8db079c079e1b0e9d1d0e579272d0ecf1e0db072d69cd39a1b5b01ad8da399a73391ce3939b46cd8c1ad35a371c9ce36c603a71b636c00
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llllllrrrrrrlllllrrlrlrl part_llllllrrrrrrlllllrrlrlrr

theorem part_llllllrrrrrrlllllrrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llllllrrrrrrlllllrrlrll part_llllllrrrrrrlllllrrlrlr

theorem part_llllllrrrrrrlllllrrlrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce63b8e31cb5b346d83cb039bc98399ada636b06c6d8db0db1b60d86e6339c73861b370db0d9c9ad1b36c366d06cd39c7380dac71ad69a8d6b0356b474ce4e99b21ad35a6ce41b2d35a3666c6cc6cccd9835a6a6b63364d6c66c81b8d8db1b80db1b46b3668d6cc1d38e9d06ace66c9ad0d9ae4d6835b335351ad96a6a0e71ce01e4ce5b63870e5b30ecd6c3706db1c1b35b4370d5a9cb4da6721b35ad0396ce0769d0dc8d6d347586b969a8d6b4c1cb9c00
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7cc3e60f3c27b39c20b66c5b636c39c3746e1e3c06cd39c738366b43669b8dc1acd9b06ccd4d66c6b360e5a6d36369806b62db1c7386ccf1c0d5b346d61ad63a36ccd1b65a01f388e6d1cda1b6c36d81b8dc3746da06d8db0d6cc6b660ec79836d1b361b68d9b07636cc3b1b6600f991cda398db61b70366c6da37036c71ad8d61d8ec1b8d9a35a8ec6d9874da00771b1e3c1b39c0db1c6cd4d9c9b390d9b3603ab98d6c1ccdb4c6d40f38b9c46cdc370db1b46d8da1ad6c366cd81ce39c3747368079c5ce2367386d86d3636366cd86b60e669cdb0e7000
  decide +kernel

theorem part_llllllrrrrrrlllllrrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llllllrrrrrrlllllrrlrrl part_llllllrrrrrrlllllrrlrrr

theorem part_llllllrrrrrrlllllrrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llllllrrrrrrlllllrrlrl part_llllllrrrrrrlllllrrlrr

theorem part_llllllrrrrrrlllllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llllllrrrrrrlllllrrll part_llllllrrrrrrlllllrrlr

theorem part_llllllrrrrrrlllllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8b9c72db1d0e1ce351b638da6d1cd8e706cd371b036c71b4e36a750399ad93a872d81e4cec70ead9a3686e5c8793a0396d4e5b26b439ad350359ae47670e4d6a6d0f31c6db1b0e073979306d8e36c6d0d8e71b361c396672cc366b4d686cd686acd966ac3566cb4d5a06ce369b41b636c366c6cd8399ce06b5a635ac35ab1ad5839636c6d86d8db06c0dd38672e70c72d91b638d9cb4d686ce56a0e5ce0db1b86b636c1b9c0ec66d8da1b1b638da6d0d806d4e366cb4d686b5603b1763b0dc63b1e61ad730db03791b6366b4e03b1d1e63a1da3b383ad86e66e0078b9974cd1e32db1c6a1ae6399c9d33b1806d34e66e70c6b4373343a72a74e3339c72631e32db193566cc6ce3483a71d3680
  decide +kernel

theorem part_llllllrrrrrrlllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llllllrrrrrrlllllrrl part_llllllrrrrrrlllllrrr

theorem part_llllllrrrrrrlllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrlllllrl part_llllllrrrrrrlllllrr

theorem part_llllllrrrrrrlllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_llllllrrrrrrllllll part_llllllrrrrrrlllllr

theorem part_llllllrrrrrrllllrlllllll : start.l.l.l.l.l.l.r.r.r.r.r.r.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d68ce9adc46397267931b936c5ce2360
  decide +kernel
