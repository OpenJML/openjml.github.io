// openjml --esc AssumeExampleSortingMaxAns.java
public class AssumeExampleSortingMaxAns {
    public int sortFindMax(int[] a) {
        //@ assume a != null; // implicit in JML
        // first assume below
        //@ assume 0 < a.length;
        int max;
        int i = 0;

        for (i = 0; i < a.length-1; i++) {
            //@ assume 0 <= i;
            //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);

            for (int j = i+1; j < a.length; j++) {
                //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
                //@ assume (\forall int l,m; 0 <= l < i < m < a.length; a[l] <= a[m]);
                //@ assume (\forall int n; i < n < j; a[i] <= a[n]);

                //@ assume 0 <= i < j;
                if (a[i] > a[j]) {
                    int temp = a[i];
                    a[i] = a[j];
                    a[j] = temp;
                }
            }
            //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
            //@ assume (\forall int l,m; 0 <= l < i < m < a.length; a[l] <= a[m]);
        }
        //@ assume i == a.length-1;
        //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
        max = a[a.length-1];
        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        //@ assert (\exists int l; 0 <= l && l < a.length; a[l] == max); 
        return max;
    }
}
